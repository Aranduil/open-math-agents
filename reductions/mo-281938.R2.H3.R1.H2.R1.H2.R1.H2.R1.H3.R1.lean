import OMAReductions.R_mo_281938_R2_H3_R1_H2_R1_H2_R1_H2_R1

/-!
OpenAI, openai/math (Apache-2.0), lean/OAI/NumberTheory/Transcendence
https://github.com/openai/math/tree/25d68c071b4859f800ddbe07a3d51f37830104d2/lean
Lean port by laurilehtinen, https://github.com/lefttosolve2/open-math-agents/pull/383012
Modified for this result. Modules are regrouped by their mathematical dependencies.
-/

-- Arith.Local.StdEmb
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Arith.Local
open Cardinal
variable (p : ℕ) [Fact p.Prime]
theorem mk_padic_le_continuum : #(ℚ_[p]) ≤ 𝔠 := by
  let f : ℚ_[p] → ℚ → ℝ := fun x q => dist x q
  have hf : Function.Injective f := by
    intro x y h
    have H : dist x = dist y :=
      (Padic.denseRange_ratCast p).equalizer (by fun_prop) (by fun_prop) h
    exact dist_eq_zero.mp ((congrFun H y).trans (dist_self _))
  apply (mk_le_of_injective hf).trans
  rw [mk_arrow, mk_real, Cardinal.mkRat, lift_id, lift_id, continuum_power_aleph0]
private theorem embed_domain {R : Type} [CommRing R] [IsDomain R] [CharZero R]
    (h : #R = 𝔠) : ∃ f : R →+* ℂ, Function.Injective f := by
  let F := FractionRing R
  have hF : #F = 𝔠 := (mk_fractionRing R).trans h
  let L := AlgebraicClosure F
  have hi := (algebraMap F L).injective
  have hL : #L = 𝔠 := by
    apply le_antisymm _ (hF.ge.trans (mk_le_of_injective hi))
    exact (Algebra.IsAlgebraic.cardinalMk_le_max F L).trans
      (max_le hF.le aleph0_le_continuum)
  obtain ⟨e⟩ := IsAlgClosed.ringEquiv_of_equiv_of_charZero (K := L) (L := ℂ)
    (aleph0_lt_continuum.trans_eq hL.symm)
    (Cardinal.eq.mp (hL.trans mk_complex.symm))
  exact ⟨e.toRingHom.comp ((algebraMap F L).comp (algebraMap R F)),
    e.injective.comp (hi.comp (IsFractionRing.injective R F))⟩
private theorem exists_emb :
    ∃ σ : ℚ_[p] →+* ℂ,
      ∃ f : MvPolynomial ℂ ℚ_[p] →+* ℂ,
        Function.Injective f ∧ f.comp MvPolynomial.C = σ := by
  have h : #(MvPolynomial ℂ ℚ_[p]) = 𝔠 := by
    rw [MvPolynomial.cardinalMk_eq_max, mk_complex, sup_eq_right.mpr (mk_padic_le_continuum p),
      sup_eq_left.mpr aleph0_le_continuum]
  obtain ⟨f, hf⟩ := embed_domain h
  exact ⟨_, f, hf, rfl⟩
section
public def stdEmb : ℚ_[p] →+* ℂ := (exists_emb p).choose
theorem exists_injective_mvPolynomial_stdEmb :
    ∃ f : MvPolynomial ℂ ℚ_[p] →+* ℂ, Function.Injective f ∧ f.comp MvPolynomial.C = stdEmb p :=
  (exists_emb p).choose_spec
public def stdEmbInt : ℤ_[p] →+* ℂ :=
  (stdEmb p).comp (algebraMap _ _)
theorem stdEmbInt_apply (x : ℤ_[p]) : stdEmbInt p x = stdEmb p ↑x := rfl
theorem stdEmbInt_injective : Function.Injective (stdEmbInt p) :=
  (stdEmb p).injective.comp Subtype.val_injective
end
end OAI.NumberTheory.Transcendence.Arith.Local
end
end

-- Exponential.Displacement.Witness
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

-- Groups.Affine.Defs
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

-- Groups.Group.Relations
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Groups
open Matrix MvPolynomial
variable {n : Type*} [DecidableEq n] [Fintype n]
variable {R S : Type*} [CommRing R] [CommRing S]
public def glEntries (g : GL n R) : Bool × n × n → R
  | (false, i, j) => g.val i j
  | (true, i, j) => (g⁻¹).val i j
@[simp] lemma glEntries_false (g : GL n R) (i j : n) : glEntries g (false,i,j) = g.val i j := rfl
@[simp] lemma glEntries_true (g : GL n R) (i j : n) :
    glEntries g (true,i,j) = (g⁻¹).val i j := rfl
lemma glEntries_map (φ : R →+* S) (g : GL n R) :
    glEntries (GeneralLinearGroup.map φ g) = φ ∘ glEntries g := by
  funext ⟨b, i, j⟩
  cases b <;> rfl
lemma aeval_glEntries_map {K : Type*} [CommRing K] [Algebra K R] [Algebra K S]
    (φ : R →ₐ[K] S) (g : GL n R) (p : MvPolynomial (Bool × n × n) K) :
    aeval (glEntries (GeneralLinearGroup.map φ.toRingHom g)) p = φ (aeval (glEntries g) p) := by
  rw [glEntries_map, comp_aeval_apply]
  rfl
lemma aeval_glEntries_map_int (φ : R →+* S) (g : GL n R)
    (p : MvPolynomial (Bool × n × n) ℤ) :
    aeval (glEntries (GeneralLinearGroup.map φ g)) p = φ (aeval (glEntries g) p) :=
  aeval_glEntries_map φ.toIntAlgHom g p
public def GLRelations (K : Type*) [CommRing K] [Algebra K ℂ] (s : Set (GL n ℂ)) :
    Ideal (MvPolynomial (Bool × n × n) K) where
  carrier := {p | ∀ g ∈ s, aeval (glEntries g) p = 0}
  add_mem' ha hb g hg := by rw [_root_.map_add, ha g hg, hb g hg, add_zero]
  zero_mem' g _ := _root_.map_zero _
  smul_mem' p _ h g hg := by rw [smul_eq_mul, _root_.map_mul, h g hg, mul_zero]
lemma mem_GLRelations {K : Type*} [CommRing K] [Algebra K ℂ] {s : Set (GL n ℂ)}
    {p : MvPolynomial (Bool × n × n) K} :
    p ∈ GLRelations K s ↔ ∀ g ∈ s, aeval (glEntries g) p = 0 := .rfl
lemma comap_GLRelations (K L : Type*) [CommRing K] [CommRing L]
    [Algebra K L] [Algebra K ℂ] [Algebra L ℂ] [IsScalarTower K L ℂ]
    (s : Set (GL n ℂ)) :
    (GLRelations L s).comap (MvPolynomial.map (algebraMap K L)) = GLRelations K s := by
  ext p
  simp only [Ideal.mem_comap, mem_GLRelations, aeval_def, eval₂_map,
    IsScalarTower.algebraMap_eq K L ℂ]
public def IsModelPoint (s : Set (GL n ℂ)) (x : GL n R) : Prop :=
  ∀ p ∈ GLRelations ℤ s, aeval (glEntries x) p = 0
lemma isModelPoint_of_mem {s : Set (GL n ℂ)} {x : GL n ℂ} (hx : x ∈ s) :
    IsModelPoint s x :=
  fun _ hp => mem_GLRelations.mp hp x hx
lemma IsModelPoint.map {s : Set (GL n ℂ)} {x : GL n R} (hx : IsModelPoint s x) (f : R →+* S) :
    IsModelPoint s (GeneralLinearGroup.map f x) := by
  intro p hp
  rw [aeval_glEntries_map_int, hx p hp, _root_.map_zero]
lemma IsModelPoint.of_map {s : Set (GL n ℂ)} {x : GL n R} (f : R →+* S) (hf : Function.Injective f)
    (hx : IsModelPoint s (GeneralLinearGroup.map f x)) : IsModelPoint s x := by
  intro p hp
  apply hf
  rw [← aeval_glEntries_map_int, hx p hp, _root_.map_zero]
section
variable (n R)
public def glVars (b : Bool) : Matrix n n (MvPolynomial (Bool × n × n) R) :=
  of fun i j => X (b,i,j)
variable {n} [Algebra R ℂ]
lemma glVars_mul_mem_GLRelations (s : Set (GL n ℂ)) (b : Bool) (i j : n) :
    (glVars n R b * glVars n R (!b) - 1) i j ∈ GLRelations R s := by
  intro g _
  cases b
  · have h := congrArg (fun x : Matrix n n ℂ => x i j) g.mul_inv
    simpa [mul_apply, glVars, one_apply, sub_eq_zero] using h
  · have h := congrArg (fun x : Matrix n n ℂ => x i j) g.inv_mul
    simpa [mul_apply, glVars, one_apply, sub_eq_zero] using h
end
lemma isRadical_GLRelations [Algebra R ℂ] (s : Set (GL n ℂ)) :
    (GLRelations R s).IsRadical := by
  rintro p ⟨k, h⟩ g hg
  specialize h g hg
  rw [_root_.map_pow] at h
  by_contra h'
  exact pow_ne_zero _ h' h
end OAI.NumberTheory.Transcendence.Groups
end
end

-- Groups.MatrixField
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

-- Mobile.Machine
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Mobile.Layout
public def routed {R S V U : Type} [DecidableEq S] [Zero R]
    (p : Equiv.Perm S) (A : S → Matrix V U R) : Matrix (S × V) (S × U) R :=
  Matrix.of fun i j => if i.1 = p j.1 then A j.1 i.2 j.2 else 0
end OAI.NumberTheory.Transcendence.Mobile.Layout
end
end
end

-- Shared.FieldDerivation
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.FieldDerivation
section
variable {F K E : Type*} [Field F] [Field K] [Field E]
public def prolong [Algebra F K] [Algebra K E] (D : Derivation F K K) :
    K →+* TrivSqZeroExt E E where
  toFun x := (algebraMap K E x, algebraMap K E (D x))
  map_one' := by ext <;> simp
  map_zero' := by ext <;> simp
  map_add' x y := by
    simp only [map_add]
    rfl
  map_mul' x y := by
    apply TrivSqZeroExt.ext
    · exact map_mul (algebraMap K E) x y
    · change algebraMap K E (D (x * y)) =
        algebraMap K E x * algebraMap K E (D y) + algebraMap K E (D x) * algebraMap K E y
      simp [Derivation.leibniz, smul_eq_mul, mul_comm]
public def extract [Algebra F E] (f : E →+* TrivSqZeroExt E E) (fst : ∀ x, (f x).fst = x)
    (zero : ∀ a : F, (f (algebraMap F E a)).snd = 0) : Derivation F E E where
  toFun x := (f x).snd
  map_add' x y := by simp
  map_smul' c x := by simp [Algebra.smul_def, TrivSqZeroExt.snd_mul, fst, zero]
  map_one_eq_zero' := by change (f 1).snd = 0; simp
  leibniz' x y := by
    change (f (x * y)).snd = x • (f y).snd + y • (f x).snd
    simp [TrivSqZeroExt.snd_mul, fst, smul_eq_mul, mul_comm]
end
private theorem smooth (K E : Type*) [Field K] [Field E] [Algebra K E] [CharZero E] :
    Algebra.FormallySmooth K E := by
  obtain ⟨ι, x, hx⟩ := exists_isTranscendenceBasis' K E
  have := hx.isAlgebraic_field
  exact Algebra.FormallySmooth.of_algebraicIndependent_of_isSeparable hx.1
private theorem section_of_smooth {A E : Type*} [CommRing A] [Field E] [Algebra A E]
    [Algebra.FormallySmooth A E] (q : A →+* TrivSqZeroExt E E)
    (hq : ∀ a, (q a).fst = algebraMap A E a) :
    ∃ f : E →+* TrivSqZeroExt E E, (∀ a, (f a).fst = a) ∧
      ∀ a : A, f (algebraMap A E a) = q a := by
  let : Algebra A (TrivSqZeroExt E E) := q.toAlgebra
  let π : TrivSqZeroExt E E →ₐ[A] E :=
    { (TrivSqZeroExt.fstHom E E E).toRingHom with commutes' := hq }
  have ep : Function.Surjective π := fun x => ⟨(x, 0), rfl⟩
  have hn : IsNilpotent (RingHom.ker π) := ⟨2, TrivSqZeroExt.kerIdeal_sq E E⟩
  let f := Algebra.FormallySmooth.liftOfSurjective (AlgHom.id A E) π ep hn
  exact ⟨f.toRingHom, Algebra.FormallySmooth.liftOfSurjective_apply _ π ep hn, f.commutes⟩
open scoped IntermediateField.algebraAdjoinAdjoin in
theorem lift_independent {K E : Type*} [Field K] [Field E] [Algebra K E] [CharZero E]
    {ι : Type*} {x : ι → E} (hx : AlgebraicIndependent K x) (v : ι → E)
    (d : K →+* TrivSqZeroExt E E) (hd : ∀ a, (d a).fst = algebraMap K E a) :
    ∃ f : E →+* TrivSqZeroExt E E, (∀ a, (f a).fst = a) ∧
      (∀ a : K, f (algebraMap K E a) = d a) ∧ ∀ i, (f (x i)).snd = v i := by
  let A := Algebra.adjoin K (Set.range x)
  let L := IntermediateField.adjoin K (Set.range x)
  have : Algebra.FormallySmooth A L := .of_isLocalization (nonZeroDivisors A)
  have : Algebra.FormallySmooth L E := smooth L E
  have : Algebra.FormallySmooth A E := .comp A L E
  let y : ι → TrivSqZeroExt E E := fun i => (x i, v i)
  let φ := MvPolynomial.eval₂Hom d y
  have hC (r : K) : φ (MvPolynomial.C r) = d r := MvPolynomial.eval₂Hom_C d y r
  have hX (i : ι) : φ (MvPolynomial.X i) = y i := MvPolynomial.eval₂Hom_X' d y i
  let π := (TrivSqZeroExt.fstHom E E E).toRingHom
  have hh : π.comp φ = (MvPolynomial.aeval x).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simpa [hC, π] using hd a
    · intro i
      simp [hX, π, y]
      rfl
  let q : A →+* TrivSqZeroExt E E := φ.comp hx.aevalEquiv.symm.toRingHom
  have eval (p : MvPolynomial ι K) : q (hx.aevalEquiv p) = φ p := by
    change φ (hx.aevalEquiv.symm (hx.aevalEquiv p)) = _
    rw [AlgEquiv.symm_apply_apply]
  have hq (a : A) : (q a).fst = algebraMap A E a := by
    obtain ⟨p, rfl⟩ := hx.aevalEquiv.surjective a
    rw [eval, hx.algebraMap_aevalEquiv]
    exact DFunLike.congr_fun hh p
  obtain ⟨f, hf, hf'⟩ := section_of_smooth q hq
  have hp (p : MvPolynomial ι K) : f (MvPolynomial.aeval x p) = φ p := by
    rw [← hx.algebraMap_aevalEquiv, hf', eval]
  refine ⟨f, hf, ?_, ?_⟩
  · intro a
    simpa [hC] using hp (MvPolynomial.C a)
  · intro i
    simpa [hX, y] using congrArg TrivSqZeroExt.snd (hp (MvPolynomial.X i))
section
variable {F K E : Type*} [Field F] [Field K] [Field E] [Algebra K E] [CharZero E]
theorem extend_derivation [Algebra F K] [Algebra F E] [IsScalarTower F K E]
    {ι : Type*} {x : ι → E} (h : AlgebraicIndependent K x) (D : Derivation F K K) (v : ι → E) :
    ∃ D' : Derivation F E E, (∀ a, D' (algebraMap K E a) = algebraMap K E (D a)) ∧
      ∀ i, D' (x i) = v i := by
  obtain ⟨f, hf, hc, hi⟩ := lift_independent h v (prolong D) (fun _ => rfl)
  have extend (x : K) : (f (algebraMap K E x)).snd = algebraMap K E (D x) := by rw [hc]; rfl
  have hz (a : F) : (f (algebraMap F E a)).snd = 0 := by
    rw [IsScalarTower.algebraMap_apply F K E, extend, D.map_algebraMap, map_zero]
  exact ⟨extract f hf hz, extend, hi⟩
theorem derivation_of_independent {ι : Type*} {x : ι → E}
    (hx : AlgebraicIndependent K x) (v : ι → E) :
    ∃ D : Derivation K E E, ∀ i, D (x i) = v i := by
  obtain ⟨D, _, h⟩ := extend_derivation hx (0 : Derivation K K K) v
  exact ⟨D, h⟩
variable {y : E}
theorem deriv_zero_of_isAlgebraic (D : Derivation K E E) (h : IsAlgebraic K y) :
    D y = 0 := by
  have : CharZero K := CharZero.of_module E
  have hsep := (minpoly.irreducible h.isIntegral).separable
  have hp := D.map_aeval (minpoly K y) y
  rw [minpoly.aeval, map_zero, smul_eq_mul] at hp
  exact (mul_eq_zero.mp hp.symm).resolve_left (hsep.aeval_derivative_ne_zero (minpoly.aeval ..))
theorem isAlgebraic_iff_deriv_zero : IsAlgebraic K y ↔ ∀ D : Derivation K E E, D y = 0 := by
  refine ⟨fun h D => deriv_zero_of_isAlgebraic D h, fun h => ?_⟩
  by_contra hy
  have hyt : AlgebraicIndependent K (fun _ : Unit => y) :=
    algebraicIndependent_unique_type_iff.mpr hy
  obtain ⟨D, hD⟩ := derivation_of_independent hyt (fun _ => 1)
  exact zero_ne_one ((h D).symm.trans (hD ()))
open IntermediateField
variable {s : Set E} {D D' : Derivation K E E}
omit [CharZero E] in
private theorem deriv_zero_adjoin (h : ∀ x ∈ s, D x = 0) (hy : y ∈ adjoin K s) :
    D y = 0 := by
  induction hy using adjoin_induction with
  | mem x hx => exact h x hx
  | algebraMap x => exact D.map_algebraMap x
  | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
  | mul x y _ _ hx hy => rw [D.leibniz, hx, hy, smul_zero, smul_zero, add_zero]
  | inv x _ hx => rw [D.leibniz_inv, hx, smul_zero]
theorem deriv_zero_of_isAlgebraic_adjoin
    (hy : IsAlgebraic (adjoin K s) y) (h : ∀ x ∈ s, D x = 0) : D y = 0 := by
  let d : Derivation (adjoin K s) E E := {
    toFun := D
    map_add' := map_add D
    map_smul' := by
      intro a x
      change D (a.val * x) = a.val * D x
      rw [D.leibniz, deriv_zero_adjoin h a.property, smul_zero, add_zero, smul_eq_mul]
    map_one_eq_zero' := D.map_one_eq_zero
    leibniz' := D.leibniz }
  exact deriv_zero_of_isAlgebraic d hy
theorem deriv_eq_of_isAlgebraic_adjoin
    (hy : IsAlgebraic (adjoin K s) y) (h : ∀ x ∈ s, D x = D' x) : D y = D' y := by
  rw [← sub_eq_zero, ← Derivation.sub_apply]
  exact deriv_zero_of_isAlgebraic_adjoin hy fun x hx =>
    by rw [Derivation.sub_apply, sub_eq_zero, h x hx]
open scoped IntermediateField.algebraAdjoinAdjoin in
theorem algebraicIndependent_iff_deriv {ι : Type*} {x : ι → E} :
    AlgebraicIndependent K x ↔
      ∀ v : ι → E, ∃ D : Derivation K E E, ∀ i, D (x i) = v i := by
  refine ⟨derivation_of_independent, fun h => ?_⟩
  classical
  apply algebraicIndependent_of_finite_type' (algebraMap K E).injective
  intro t _ _ i hi halg
  obtain ⟨D, hD⟩ := h fun j => if j ∈ t then 0 else 1
  have hne : D (x i) ≠ 0 := by rw [hD, if_neg hi]; exact one_ne_zero
  let s := x '' t
  have his : IsAlgebraic (adjoin K s) (x i) :=
    halg.extendScalars (IsFractionRing.injective (Algebra.adjoin K s) (adjoin K s))
  apply hne
  apply deriv_zero_of_isAlgebraic_adjoin his
  rintro _ ⟨j, hj, rfl⟩
  rw [hD, if_pos hj]
theorem deriv_intertwine_of_isAlgebraic_adjoin
    {L : Type*} [Field L] [Algebra K L] {D₂ : Derivation K L L}
    (e : E ≃ₐ[K] L)
    (hy : IsAlgebraic (adjoin K s) y)
    (h : ∀ x ∈ s, e (D x) = D₂ (e x)) : e (D y) = D₂ (e y) := by
  let d : Derivation K E E := {
    toFun x := e.symm (D₂ (e x))
    map_add' := by intros; simp
    map_smul' := by intros; simp
    map_one_eq_zero' := by change e.symm (D₂ (e 1)) = 0; simp
    leibniz' := by
      intro a b
      change e.symm (D₂ (e _)) = a * e.symm (D₂ (e b)) + b * e.symm (D₂ (e a))
      simp [D₂.leibniz, smul_eq_mul] }
  apply e.symm.injective
  rw [e.symm_apply_apply]
  exact deriv_eq_of_isAlgebraic_adjoin (D' := d) hy fun x hx =>
    show D x = e.symm (D₂ (e x)) by rw [← h x hx, e.symm_apply_apply]
end
end OAI.NumberTheory.Transcendence.FieldDerivation
end
end

-- Shared.ProdRightComm
section
section
namespace OAI.NumberTheory.Transcendence
variable (A B C : Type*)
public def prodRightComm : (A × B) × C ≃ (A × C) × B :=
  (Equiv.prodAssoc ..).trans
    ((Equiv.prodCongr (.refl _) (Equiv.prodComm ..)).trans (Equiv.prodAssoc ..).symm)
lemma prodRightComm_symm : (prodRightComm A B C).symm = prodRightComm A C B := rfl
lemma prodRightComm_apply (x : (A × B) × C) :
    prodRightComm A B C x = ((x.1.1, x.2), x.1.2) := rfl
end OAI.NumberTheory.Transcendence
end
end

-- Groups.Affine.Regular
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Groups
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
open OAI.NumberTheory.Transcendence.Groups
variable {X Y : Type} [Preaffine X] [Preaffine Y]
theorem _root_.OAI.NumberTheory.Transcendence.Groups.Regular.add [Add Y] [RegularAdd Y]
    {f g : X → Y} (hf : Regular f) (hg : Regular g) :
    Regular fun x => f x + g x :=
  RegularAdd.regular_add.comp (hf.prodMk hg)
theorem _root_.OAI.NumberTheory.Transcendence.Groups.Regular.neg [Neg Y] [RegularNeg Y]
    {f : X → Y} (hf : Regular f) :
    Regular fun x => -f x :=
  RegularNeg.regular_neg.comp hf
theorem _root_.OAI.NumberTheory.Transcendence.Groups.Regular.sub [SubNegMonoid Y]
    [RegularAdd Y] [RegularNeg Y] {f g : X → Y}
    (hf : Regular f) (hg : Regular g) :
    Regular fun x => f x - g x :=
  (hf.add hg.neg).congr fun _ => (sub_eq_add_neg _ _).symm
theorem _root_.OAI.NumberTheory.Transcendence.Groups.Regular.nsmul [AddMonoid Y] [RegularAdd Y]
    {f : X → Y} (hf : Regular f) (n : ℕ) :
    Regular fun x => n • f x := by
  induction n with
  | zero => simpa only [zero_nsmul] using (regular_const (X := X) (y := (0 : Y)))
  | succ n ih => simpa only [succ_nsmul] using ih.add hf
theorem _root_.OAI.NumberTheory.Transcendence.Groups.Regular.zsmul [SubNegMonoid Y]
    [RegularAdd Y] [RegularNeg Y] {f : X → Y} (hf : Regular f) (n : ℤ) :
    Regular fun x => n • f x := by
  cases n with
  | ofNat n => simpa only [Int.ofNat_eq_natCast, natCast_zsmul] using hf.nsmul n
  | negSucc n => simpa only [negSucc_zsmul] using (hf.nsmul (n + 1)).neg
theorem _root_.OAI.NumberTheory.Transcendence.Groups.regular_finsetSum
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
end OAI.NumberTheory.Transcendence.Groups
end
end

-- Groups.Affine.Twist
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Groups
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
@[simp] theorem _simp_b7bd_twist_mul_1 : ∀ {X : Type} {inst : OAI.NumberTheory.Transcendence.Groups.HasSigma X} {inst_1 : Mul.{0} X} [self : OAI.NumberTheory.Transcendence.Groups.TwistMul X] (σ : OAI.NumberTheory.Transcendence.Groups.GalC) (x y : X), Eq.{1} (OAI.NumberTheory.Transcendence.Groups.HasSigma.twist σ (HMul.hMul.{0, 0, 0} x y)) (HMul.hMul.{0, 0, 0} (OAI.NumberTheory.Transcendence.Groups.HasSigma.twist σ x) (OAI.NumberTheory.Transcendence.Groups.HasSigma.twist σ y)) := @_root_.OAI.NumberTheory.Transcendence.Groups.TwistMul.twist_mul
@[simp] theorem _simp_b7bd_twist_add_2 : ∀ {X : Type} {inst : OAI.NumberTheory.Transcendence.Groups.HasSigma X} {inst_1 : Add.{0} X} [self : OAI.NumberTheory.Transcendence.Groups.TwistAdd X] (σ : OAI.NumberTheory.Transcendence.Groups.GalC) (x y : X), Eq.{1} (OAI.NumberTheory.Transcendence.Groups.HasSigma.twist σ (HAdd.hAdd.{0, 0, 0} x y)) (HAdd.hAdd.{0, 0, 0} (OAI.NumberTheory.Transcendence.Groups.HasSigma.twist σ x) (OAI.NumberTheory.Transcendence.Groups.HasSigma.twist σ y)) := @_root_.OAI.NumberTheory.Transcendence.Groups.TwistAdd.twist_add
public def twistMulEquiv [Mul X] [TwistMul X] (σ : GalC) : X ≃* X where
  __ := twistEquiv σ
  map_mul' := twist_mul _
@[simp] theorem twistMulEquiv_apply [Mul X] [TwistMul X]
    (σ : GalC) (x : X) : twistMulEquiv σ x = twist σ x := rfl
section
open OAI.NumberTheory.Transcendence.Groups
variable {X Y : Type} [HasSigma X] [HasSigma Y]
public def _root_.OAI.NumberTheory.Transcendence.Groups.twistAddEquiv [Add X] [TwistAdd X] (σ : GalC) : X ≃+ X where
  __ := twistEquiv σ
  map_add' := twist_add _
@[simp] theorem _root_.OAI.NumberTheory.Transcendence.Groups.twistAddEquiv_apply [Add X] [TwistAdd X]
    (σ : GalC) (x : X) : twistAddEquiv σ x = twist σ x := rfl
@[simp] theorem _root_.OAI.NumberTheory.Transcendence.Groups.twist_zero [AddMonoid X] [TwistAdd X] (σ : GalC) :
    twist σ (0 : X) = 0 :=
  map_zero (twistAddEquiv σ : X ≃+ X)
@[simp] theorem _root_.OAI.NumberTheory.Transcendence.Groups.twist_neg [AddGroup X] [TwistAdd X] (σ : GalC) (x : X) :
    twist σ (-x) = -twist σ x :=
  map_neg (twistAddEquiv σ) x
@[simp] theorem _root_.OAI.NumberTheory.Transcendence.Groups.twist_sub [AddGroup X] [TwistAdd X] (σ : GalC) (x y : X) :
    twist σ (x - y) = twist σ x - twist σ y :=
  map_sub (twistAddEquiv σ) x y
@[simp] theorem _root_.OAI.NumberTheory.Transcendence.Groups.twist_nsmul [AddMonoid X] [TwistAdd X]
    (σ : GalC) (x : X) (n : ℕ) : twist σ (n • x) = n • twist σ x :=
  map_nsmul (twistAddEquiv σ) n x
@[simp] theorem _root_.OAI.NumberTheory.Transcendence.Groups.twist_zsmul [AddGroup X] [TwistAdd X]
    (σ : GalC) (x : X) (n : ℤ) : twist σ (n • x) = n • twist σ x :=
  map_zsmul (twistAddEquiv σ) n x
@[simp] theorem _root_.OAI.NumberTheory.Transcendence.Groups.twist_finsetSum [AddCommMonoid X] [TwistAdd X] {ι : Type*}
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
end OAI.NumberTheory.Transcendence.Groups
section
open OAI.NumberTheory.Transcendence.Groups
variable {X Y : Type} [HasSigma X] [HasSigma Y] {K : Type} [Field K] [Algebra K ℂ]
@[simp] theorem _root_.OAI.NumberTheory.Transcendence.Groups.isRationalPoint_zero [AddMonoid X] [TwistAdd X] :
    IsRationalPoint K (0 : X) :=
  fun σ _ => twist_zero σ
theorem _root_.OAI.NumberTheory.Transcendence.Groups.IsRationalPoint.add [Add X] [TwistAdd X]
    {x y : X} (hx : IsRationalPoint K x) (hy : IsRationalPoint K y) :
    IsRationalPoint K (x + y) := by
  intro σ h
  rw [twist_add, hx σ h, hy σ h]
theorem _root_.OAI.NumberTheory.Transcendence.Groups.IsRationalPoint.neg [AddGroup X] [TwistAdd X] {x : X}
    (hx : IsRationalPoint K x) : IsRationalPoint K (-x) := by
  intro σ h
  rw [twist_neg, hx σ h]
theorem _root_.OAI.NumberTheory.Transcendence.Groups.EquivariantOver.add [Add Y] [TwistAdd Y]
    {f g : X → Y} (hf : EquivariantOver K f) (hg : EquivariantOver K g) :
    EquivariantOver K (fun x => f x + g x) := by
  intro σ h x
  rw [twist_add, hf σ h, hg σ h]
theorem _root_.OAI.NumberTheory.Transcendence.Groups.EquivariantOver.neg [AddGroup Y] [TwistAdd Y]
    {f : X → Y} (hf : EquivariantOver K f) :
    EquivariantOver K (fun x => -f x) := by
  intro σ h x
  rw [twist_neg, hf σ h]
theorem _root_.OAI.NumberTheory.Transcendence.Groups.RationalOn.add [Add Y] [TwistAdd Y] {s : Set X}
    {f g : s → Y} (hf : RationalOn K f) (hg : RationalOn K g) :
    RationalOn K (fun x => f x + g x) := by
  intro σ h x hx hx'
  rw [twist_add, hf σ h x hx hx', hg σ h x hx hx']
theorem _root_.OAI.NumberTheory.Transcendence.Groups.RationalOn.neg [AddGroup Y] [TwistAdd Y] {s : Set X}
    {f : s → Y} (hf : RationalOn K f) :
    RationalOn K (fun x => -f x) := by
  intro σ h x hx hx'
  rw [twist_neg, hf σ h x hx hx']
end
end
end

-- Groups.Group.Defs
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Groups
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
end OAI.NumberTheory.Transcendence.Groups
end
end

-- Groups.Group.Localization
section
section
namespace OAI.NumberTheory.Transcendence.Groups
open Matrix MvPolynomial
variable {n : Type*} [DecidableEq n] [Fintype n]
variable {R S : Type*} [CommRing R] [CommRing S]
theorem exists_GL_map (f : R →+* S) (hf : Function.Injective f)
    (g : GL n S) (hg : ∀ i, glEntries g i ∈ Set.range f) :
    ∃ h, GeneralLinearGroup.map f h = g := by
  choose a ha using hg
  let M (b : Bool) : Matrix n n R := of fun i j => a (b,i,j)
  have h₀ : f.mapMatrix (M false) = g.val := Matrix.ext fun i j => ha (false,i,j)
  have h₁ : f.mapMatrix (M true) = g.inv := Matrix.ext fun i j => ha (true,i,j)
  have hi : Function.Injective (f.mapMatrix (m := n)) :=
    fun _ _ h => Matrix.ext fun _ _ => hf (congrFun (congrFun h _) _)
  refine ⟨⟨M false, M true, hi ?_, hi ?_⟩, Units.ext h₀⟩
  · rw [_root_.map_mul, _root_.map_one, h₀, h₁, g.val_inv]
  · rw [_root_.map_mul, _root_.map_one, h₀, h₁, g.inv_val]
noncomputable local instance _linst_algMvPoly.{_su0, _su1, _su2} {R : Type _su0} {S : Type _su1} {σ : Type _su2} [CommSemiring R] [CommSemiring S] [Algebra R S] : Algebra (MvPolynomial σ R) (MvPolynomial σ S) := MvPolynomial.algebraMvPolynomial
variable {σ : Type*}
theorem clear_poly_denoms (M : Submonoid R) [Algebra R S] [IsLocalization M S]
    (p : MvPolynomial σ S) :
    ∃ r ∈ M, ∃ q, MvPolynomial.map (algebraMap R S) q = C (algebraMap R S r) * p := by
  obtain ⟨⟨q, y, r, hr, rfl⟩, h⟩ := IsLocalization.surj (M.map <| C (σ := σ)) p
  refine ⟨r, hr, q, ?_⟩
  rw [mul_comm]
  simpa only [MvPolynomial.algebraMap_def, map_C] using h.symm
theorem clear_poly_denoms_int (p : MvPolynomial σ ℚ) :
    ∃ d : ℤ, d ≠ 0 ∧ ∃ q, MvPolynomial.map (algebraMap ℤ ℚ) q = (d : MvPolynomial σ ℚ) * p := by
  obtain ⟨d, hd, q, h⟩ := clear_poly_denoms (nonZeroDivisors ℤ) p
  exact ⟨d, nonZeroDivisors.ne_zero hd, q, by simpa using h⟩
theorem map_GLRelations_localization (M : Submonoid R) [Algebra R S] [IsLocalization M S]
    [Algebra R ℂ] [Algebra S ℂ] [IsScalarTower R S ℂ]
    (s : Set (GL n ℂ)) :
    (GLRelations R s).map (MvPolynomial.map (algebraMap R S)) = GLRelations S s := by
  rw [← comap_GLRelations R S, ← MvPolynomial.algebraMap_def]
  exact IsLocalization.map_under (M.map (C (σ := Bool × n × n))) _ _
theorem map_GLRelations_int (s : Set (GL n ℂ)) :
    (GLRelations ℤ s).map (MvPolynomial.map (algebraMap ℤ ℚ)) = GLRelations ℚ s :=
  map_GLRelations_localization (nonZeroDivisors ℤ) s
end OAI.NumberTheory.Transcendence.Groups
end
end

-- Mobile.Algebra
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Mobile.Layout
open Matrix
variable {R K : Type}
lemma ite_hMul {A B C : Type*} [HMul A B C] (p : Prop) [Decidable p] (a a' : A) (b : B) :
    (if p then a else a') * b = if p then a * b else a' * b := by split <;> rfl
lemma hMul_ite {A B C : Type*} [HMul A B C] (p : Prop) [Decidable p] (a : A) (b b' : B) :
    a * (if p then b else b') = if p then a * b else a * b' := by split <;> rfl
section Blocks
variable {I J L S U V W : Type}
public def blk (A : Matrix (I × V) (J × U) R) (i : I) (j : J) : Matrix V U R :=
  A.submatrix (Prod.mk i) (Prod.mk j)
lemma blk_apply (A : Matrix (I × V) (J × U) R) (i j v u) :
    blk A i j v u = A (i,v) (j,u) := rfl
lemma blk_ext {A B : Matrix (I × V) (J × U) R}
    (h : ∀ i j, blk A i j = blk B i j) : A = B := by
  ext ⟨i,v⟩ ⟨j,u⟩
  exact congrFun (congrFun (h i j) v) u
section
variable [Semiring R]
lemma blk_mul [Fintype J] [Fintype V]
    (A : Matrix (I × W) (J × V) R) (B : Matrix (J × V) (L × U) R) (i k) :
    blk (A * B) i k = ∑ j, blk A i j * blk B j k := by
  ext w u
  rw [blk_apply, mul_apply, Fintype.sum_prod_type, Matrix.sum_apply]
  rfl
lemma blk_one [DecidableEq I] [DecidableEq U] (i j : I) :
    blk (1 : Matrix (I × U) (I × U) R) i j = if i = j then 1 else 0 := by
  ext
  by_cases h : i = j <;> simp [blk_apply, Matrix.one_apply, h]
lemma blk_routed [DecidableEq S] (p : Equiv.Perm S)
    (A : S → Matrix V U R) (i j) :
    blk (routed p A) i j = if i = p j then A j else 0 := by
  ext
  by_cases h : i = p j <;> simp [blk_apply, routed, h]
variable [DecidableEq S]
lemma routed_one [DecidableEq U] :
    routed (1 : Equiv.Perm S) (fun _ => (1 : Matrix U U R)) = 1 := by
  apply blk_ext; intro i j
  rw [blk_routed, blk_one]
  rfl
variable [Fintype S] [Fintype V]
lemma blk_mul_routed
    (A : Matrix (I × W) (S × V) R)
    (p : Equiv.Perm S) (B : S → Matrix V U R) (i j) :
    blk (A * routed p B) i j = blk A i (p j) * B j := by
  simp [blk_mul, blk_routed, hMul_ite]
lemma blk_routed_mul
    (p : Equiv.Perm S) (A : S → Matrix W V R)
    (B : Matrix (S × V) (J × U) R) (i j) :
    blk (routed p A * B) (p i) j = A i * blk B i j := by
  simp [blk_mul, blk_routed, ite_hMul]
lemma routed_mul_routed (p q : Equiv.Perm S)
    (A : S → Matrix W V R) (B : S → Matrix V U R) :
    routed p A * routed q B = routed (p*q) (fun i => A (q i) * B i) := by
  apply blk_ext; intro i j
  simp [blk_mul_routed, blk_routed, ite_hMul]; rfl
end
end Blocks
end OAI.NumberTheory.Transcendence.Mobile.Layout
end
end
end

-- Groups.Motion.Defs
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Groups
open Arith.Local Matrix MvPolynomial Filter
variable {n : Type} [DecidableEq n] [Fintype n]
public def Motion (G : Subgroup (GL n ℂ)) (S : Set Nat.Primes)
    {A : Type} (ρ : ↥S × A → GL n ℂ) : Prop :=
  ∀ f : MvPolynomial (n × n) ℤ, (∃ g ∈ G, aeval (fun ij => g.val ij.1 ij.2) f ≠ 0) →
    ∃ K : IntermediateField ℚ ℂ, NumberField K ∧
      ∀ᶠ p : S in cofinite, (K →+* ℚ_[p.val.val]) →
        ∃ σ : A, ∃ g : GL n ℤ_[p.val.val],
          GeneralLinearGroup.map (stdEmbInt _) g = ρ (p, σ) ∧
          IsUnit (aeval (fun ij => g.val ij.1 ij.2) f)
public def ResidualBoundedIndex (G : Subgroup (GL n ℂ)) (S : Set Nat.Primes)
    {A : Type} (ρ : ↥S × A → GL n ℂ) : Prop :=
  ∃ d : ℕ, ∀ᶠ p : S in cofinite,
    ∃ ambient image : Subgroup (GL n (ZMod p.val.val)),
      (∀ x, IsModelPoint (G : Set (GL n ℂ)) x → x ∈ ambient) ∧
      image ≤ ambient ∧
      image.relIndex ambient ≤ d ∧
      (∀ y ∈ image, ∃ σ : A, ∃ g : GL n ℤ_[p.val.val],
        GeneralLinearGroup.map (stdEmbInt _) g = ρ (p, σ) ∧
        GeneralLinearGroup.map PadicInt.toZMod g = y)
namespace Motion
variable {G : Subgroup (GL n ℂ)} {S : Set Nat.Primes}
    {A : Type} {ρ : ↥S × A → GL n ℂ}
theorem mono_left (h : Motion G S ρ) {H : Subgroup (GL n ℂ)} (hH : H ≤ G) :
    Motion H S ρ := by
  rintro f ⟨g, hg, hfg⟩
  exact h f ⟨g, hH hg, hfg⟩
theorem mono_right (h : Motion G S ρ) {B : Type} {ρ' : ↥S × B → GL n ℂ}
    (hρ : ∀ᶠ p : S in cofinite, ∀ σ, ∃ τ, ρ' (p, τ) = ρ (p, σ)) :
    Motion G S ρ' := by
  intro f hf
  obtain ⟨K, hK, hk⟩ := h f hf
  refine ⟨K, hK, ?_⟩
  filter_upwards [hk, hρ] with p hp h'p ι
  obtain ⟨σ, g, hg, hu⟩ := hp ι
  obtain ⟨τ, hτ⟩ := h'p σ
  exact ⟨τ, g, hg.trans hτ.symm, hu⟩
theorem restrict (h : Motion G S ρ) {S' : Set Nat.Primes} (h' : S' ⊆ S) :
    Motion G S' (fun t => ρ (Set.inclusion h' t.1, t.2)) := by
  intro f hf
  obtain ⟨K, hK, hk⟩ := h f hf
  exact ⟨K, hK, (Set.inclusion_injective h').tendsto_cofinite.eventually hk⟩
end Motion
end OAI.NumberTheory.Transcendence.Groups
end
end

-- Shared.PadicSpread
section
section
namespace OAI.NumberTheory.Transcendence
open Filter
universe u v
theorem primes_tendsto : Tendsto (fun p : Nat.Primes => p.val) cofinite atTop := by
  rw [← Nat.cofinite_eq_atTop]
  exact Subtype.val_injective.tendsto_cofinite
theorem primes_eventually_coprime {n : ℕ} (h : n ≠ 0) :
    ∀ᶠ p : Nat.Primes in cofinite, Nat.Coprime p.val n := by
  filter_upwards [primes_tendsto.eventually (eventually_gt_atTop n)] with p hp
  exact p.prop.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero h) hp)
theorem primes_eventually_isCoprime {z : ℤ} (h : z ≠ 0) :
    ∀ᶠ p : Nat.Primes in cofinite, IsCoprime z (p.val : ℤ) := by
  filter_upwards [primes_eventually_coprime (Int.natAbs_ne_zero.mpr h)] with p hp
  simpa [Int.isCoprime_iff_nat_coprime] using hp.symm
theorem norm_le_one_of_integral {F : Type*} [NormedField F] [IsUltrametricDist F]
    [a : Algebra ℤ F] {x : F} (hx : IsIntegral ℤ x) :
    ‖x‖ ≤ 1 := by
  cases Subsingleton.elim a (Ring.toIntAlgebra F)
  exact (Valuation.integer.integers NormedField.valuation).isIntegral_iff_v_le_one.mp hx.tower_top
section
variable {K : Type v} [Field K] [Algebra ℚ K] {x : K}
theorem primes_eventually_norm_le_one (hx : IsAlgebraic ℚ x) :
    ∀ᶠ p : Nat.Primes in cofinite,
      ∀ (F : Type u) [NormedField F] [NormedAlgebra ℚ_[p.val] F] [IsUltrametricDist F],
      ∀ σ : K →+* F, ‖σ x‖ ≤ 1 := by
  obtain ⟨z, hz, hi⟩ := ((IsFractionRing.isAlgebraic_iff ℤ ℚ K).mpr hx).exists_integral_multiple
  filter_upwards [primes_eventually_isCoprime hz] with p hp F _ _ _ σ
  have h : ‖σ (z • x)‖ ≤ 1 := norm_le_one_of_integral (hi.map σ.toIntAlgHom)
  rwa [map_zsmul, zsmul_eq_mul, norm_mul, ← map_intCast (algebraMap ℚ_[p.val] F),
    norm_algebraMap, Padic.norm_intCast_eq_one_iff.mpr hp, norm_one, mul_one, one_mul] at h
theorem primes_eventually_norm_eq_one (hx : IsAlgebraic ℚ x) (hne : x ≠ 0) :
    ∀ᶠ p : Nat.Primes in cofinite,
      ∀ (F : Type u) [NormedField F] [NormedAlgebra ℚ_[p.val] F] [IsUltrametricDist F],
      ∀ σ : K →+* F, ‖σ x‖ = 1 := by
  filter_upwards [primes_eventually_norm_le_one.{u} hx,
    primes_eventually_norm_le_one.{u} hx.inv] with p hp hp' F _ _ _ σ
  specialize hp' F σ
  rw [map_inv₀, norm_inv, inv_le_one₀ (norm_pos_iff.mpr ((map_ne_zero σ).mpr hne))] at hp'
  exact le_antisymm (hp F σ) hp'
theorem primes_eventually_padic_le_one (hx : IsAlgebraic ℚ x) :
    ∀ᶠ p : Nat.Primes in cofinite, ∀ σ : K →+* ℚ_[p.val], ‖σ x‖ ≤ 1 :=
  (primes_eventually_norm_le_one hx).mono fun _ hp => hp _
end
section
variable (R : Type*) [CommRing R] [a : Algebra ℤ R] [Algebra.FiniteType ℤ R]
theorem exists_numberField_specialization [CharZero R] :
    ∃ K : IntermediateField ℚ ℂ, NumberField K ∧ Nonempty (R →+* K) := by
  cases Subsingleton.elim a (Ring.toIntAlgebra R)
  let A := TensorProduct ℤ ℚ R
  have : Module.Flat ℤ ℚ := IsLocalization.flat ℚ (nonZeroDivisors ℤ)
  have hi : Function.Injective (Algebra.TensorProduct.includeLeft : ℚ →ₐ[ℤ] A) :=
    Algebra.TensorProduct.includeLeft_injective Int.cast_injective
  have : Nontrivial A := hi.nontrivial
  obtain ⟨m, hm⟩ := Ideal.exists_maximal A
  let := Ideal.Quotient.field m
  have : Module.Finite ℚ (A ⧸ m) := finite_of_finite_type_of_isJacobsonRing ℚ (A ⧸ m)
  have : NumberField (A ⧸ m) := NumberField.of_module_finite ℚ (A ⧸ m)
  let f : A ⧸ m →ₐ[ℚ] ℂ := IsAlgClosed.lift
  refine ⟨f.fieldRange, NumberField.of_ringEquiv _ _ f.equivFieldRange.toRingEquiv, ⟨?_⟩⟩
  exact f.equivFieldRange.toAlgHom.toRingHom.comp
    ((Ideal.Quotient.mk m).comp Algebra.TensorProduct.includeRight.toRingHom)
variable {R} {K : Type*} [Field K] [NumberField K]
theorem primes_eventually_maps_integral (f : R →+* K) :
    ∀ᶠ p : Nat.Primes in cofinite, ∀ σ : K →+* ℚ_[p.val], ∀ x, ‖σ (f x)‖ ≤ 1 := by
  cases Subsingleton.elim a (Ring.toIntAlgebra R)
  obtain ⟨s, hs⟩ := Algebra.FiniteType.out (R := ℤ) (A := R)
  have : ∀ᶠ p : Nat.Primes in cofinite, ∀ x ∈ s, ∀ σ : K →+* ℚ_[p.val], ‖σ (f x)‖ ≤ 1 :=
    (eventually_all_finset s).mpr fun x _ =>
      primes_eventually_padic_le_one (Algebra.IsAlgebraic.isAlgebraic (f x))
  filter_upwards [this] with p hp σ x
  let S : Subring R := (PadicInt.subring p.val).comap (σ.comp f)
  let S' : Subalgebra ℤ R := { S with algebraMap_mem' := intCast_mem S }
  have : Algebra.adjoin ℤ (s : Set R) ≤ S' := Algebra.adjoin_le (fun x hx => hp x hx σ)
  rw [hs] at this
  exact this (Algebra.mem_top (x := x))
variable (R) in
theorem exists_padic_specialization [CharZero R] :
    ∃ K : IntermediateField ℚ ℂ, NumberField K ∧
      ∀ᶠ p : Nat.Primes in cofinite, (K →+* ℚ_[p.val]) → Nonempty (R →+* ℤ_[p.val]) := by
  obtain ⟨K, hK, ⟨f⟩⟩ := exists_numberField_specialization R
  refine ⟨K, hK, ?_⟩
  filter_upwards [primes_eventually_maps_integral f] with p hp σ
  exact ⟨(σ.comp f).codRestrict (PadicInt.subring p.val) (hp σ)⟩
end
end OAI.NumberTheory.Transcendence
end
end

-- Exponential.CharObstruction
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

-- Groups.Affine.Coordinates
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Groups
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
end OAI.NumberTheory.Transcendence.Groups
end
end

-- Groups.RationalPoint
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Groups
open Matrix
variable {K : Type} [Field K] [Algebra K ℂ]
theorem isRationalPoint_iff {z : ℂ} :
    IsRationalPoint K z ↔ z ∈ Set.range (algebraMap K ℂ) := by
  constructor
  · intro h
    have : CharZero K := CharZero.of_module ℂ
    exact (Fields.fixed_iff K z).mp (fun σ => h _ (fixes_algEquiv σ))
  · rintro ⟨x,rfl⟩
    exact isRationalPoint_algebraMap x
theorem isRationalPoint_iff_mem {F : IntermediateField K ℂ} {z : ℂ} :
    IsRationalPoint F z ↔ z ∈ F := by
  rw [isRationalPoint_iff]
  exact ⟨by rintro ⟨x,rfl⟩; exact x.2, fun h => ⟨⟨_,h⟩, rfl⟩⟩
variable {m n : Type}
theorem isRationalPoint_matrix_iff_range {A : Matrix m n ℂ} :
    IsRationalPoint K A ↔ ∃ A' : Matrix m n K, A'.map (algebraMap K ℂ) = A := by
  rw [isRationalPoint_matrix_iff]
  simp_rw [isRationalPoint_iff, Set.mem_range]
  exact ⟨fun h => by
    choose f hf using h
    exact ⟨of f, Matrix.ext hf⟩, by
    rintro ⟨A',rfl⟩ i j
    exact ⟨_,rfl⟩⟩
theorem isRationalPoint_gl_iff_range [Fintype n] [DecidableEq n] {g : GL n ℂ} :
    IsRationalPoint K g ↔ ∃ g' : GL n K,
      GeneralLinearGroup.map (algebraMap K ℂ) g' = g := by
  rw [isRationalPoint_gl_iff, isRationalPoint_matrix_iff_range]
  constructor
  · rintro ⟨A, hA⟩
    have u : IsUnit A := by
      rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
      apply ne_zero_of_map (f := algebraMap K ℂ)
      change (algebraMap K ℂ).mapMatrix A = g.val at hA
      rw [RingHom.map_det, hA]
      exact ((Matrix.isUnit_iff_isUnit_det g.val).mp g.isUnit).ne_zero
    exact ⟨u.unit, Units.ext hA⟩
  · rintro ⟨g',rfl⟩
    exact ⟨g'.val,rfl⟩
namespace IsRationalPoint
variable [Fintype n] [Fintype m] {A : Matrix m n ℂ}
theorem exists_leftInverse [DecidableEq n]
    (h : IsRationalPoint K A) (hA : Function.Injective A.mulVec) :
    ∃ B : Matrix n m ℂ, IsRationalPoint K B ∧ B * A = 1 := by
  classical
  obtain ⟨A,rfl⟩ := isRationalPoint_matrix_iff_range.mp h
  have hi : Function.Injective (toLin' A) := by
    intro v w hvw
    have e : algebraMap K ℂ ∘ v = algebraMap K ℂ ∘ w := by
      apply hA
      funext i
      change A *ᵥ v = A *ᵥ w at hvw
      rw [← RingHom.map_mulVec, ← RingHom.map_mulVec, hvw]
    exact funext fun i => (algebraMap K ℂ).injective (congrFun e i)
  obtain ⟨f, hf⟩ := LinearMap.exists_leftInverse_of_injective _
    (LinearMap.ker_eq_bot.mpr hi)
  obtain ⟨B,rfl⟩ := toLin'.surjective f
  have he : B * A = 1 := toLin'.injective (by rw [toLin'_mul, hf, toLin'_one])
  refine ⟨B.map (algebraMap K ℂ), isRationalPoint_matrix_iff_range.mpr ⟨_,rfl⟩, ?_⟩
  rw [← Matrix.map_mul, he, Matrix.map_one] <;> simp
theorem exists_rightInverse [DecidableEq m]
    (h : IsRationalPoint K A) (hA : Function.Surjective A.mulVec) :
    ∃ B : Matrix n m ℂ, IsRationalPoint K B ∧ A * B = 1 := by
  have h' : IsRationalPoint K Aᵀ :=
    isRationalPoint_matrix_iff.mpr fun _ _ => isRationalPoint_matrix_iff.mp h _ _
  have ht : Function.Injective Aᵀ.mulVec := by
    obtain ⟨B,hB⟩ := mulVec_surjective_iff_exists_right_inverse.mp hA
    intro x y hxy
    have h := congr_arg Bᵀ.mulVec hxy
    rwa [mulVec_mulVec, mulVec_mulVec, ← transpose_mul, hB, transpose_one,
      one_mulVec, one_mulVec] at h
  obtain ⟨B,hB,e⟩ := h'.exists_leftInverse ht
  exact ⟨Bᵀ, isRationalPoint_matrix_iff.mpr fun _ _ =>
    isRationalPoint_matrix_iff.mp hB _ _, by simpa using congr_arg transpose e⟩
end IsRationalPoint
end OAI.NumberTheory.Transcendence.Groups
end
end

-- Groups.Group.Regular
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Groups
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
end OAI.NumberTheory.Transcendence.Groups
end
end

-- Groups.Motion.Basic
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Groups
open Matrix MvPolynomial Filter Arith.Local
variable {m n : Type} [DecidableEq m] [Fintype m] [DecidableEq n] [Fintype n]
variable {S : Set Nat.Primes} {A : Type}
    {G : Subgroup (GL m ℂ)} {H : Subgroup (GL n ℂ)}
    {ρ : ↥S × A → GL m ℂ}
public abbrev glValues {R : Type*} [CommRing R] (g : GL n R) : n × n → R :=
  fun ij => g.val ij.1 ij.2
lemma aeval_glValues_map_int {R T : Type*} [CommRing R] [CommRing T]
    [a : Algebra ℤ R] [b : Algebra ℤ T]
    (u : R →+* T) (x : GL n R) (f : MvPolynomial (n × n) ℤ) :
    aeval (glValues (GeneralLinearGroup.map u x)) f = u (aeval (glValues x) f) := by
  cases Subsingleton.elim a (Ring.toIntAlgebra R)
  cases Subsingleton.elim b (Ring.toIntAlgebra T)
  exact (comp_aeval_apply (glValues x) u.toIntAlgHom f).symm
lemma exists_pull_glValues (F : GL m ℂ → GL n ℂ)
    (hpoly : ∃ Q : n × n → MvPolynomial (m × m) ℚ,
      ∀ x i, aeval (glValues x) (Q i) = glValues (F x) i)
    (f : MvPolynomial (n × n) ℤ) :
    ∃ d : ℤ, d ≠ 0 ∧ ∃ r : MvPolynomial (m × m) ℤ,
      ∀ x, aeval (glValues x) r = d * aeval (glValues (F x)) f := by
  obtain ⟨Q, hQ⟩ := hpoly
  obtain ⟨d, hd, r, hr⟩ := clear_poly_denoms_int
    (aeval Q (MvPolynomial.map (algebraMap ℤ ℚ) f))
  refine ⟨d, hd, r, fun x => ?_⟩
  rw [← aeval_map_algebraMap ℚ, hr, _root_.map_mul, _root_.map_intCast,
    comp_aeval_apply, aeval_map_algebraMap]
  rw [funext (hQ x)]
lemma Motion.map (h : Motion G S ρ) (F : GL m ℂ → GL n ℂ)
    (hpoly : ∃ Q : n × n → MvPolynomial (m × m) ℚ,
      ∀ x i, aeval (glValues x) (Q i) = glValues (F x) i)
    (hdom : ∀ f : MvPolynomial (n × n) ℤ,
      (∃ g ∈ H, aeval (glValues g) f ≠ 0) → ∃ x ∈ G, aeval (glValues (F x)) f ≠ 0)
    (hlift : ∀ᶠ p : S in cofinite,
      ∀ x : GL m ℤ_[p.val.val], ∃ y : GL n ℤ_[p.val.val],
        GeneralLinearGroup.map (stdEmbInt _) y = F (GeneralLinearGroup.map (stdEmbInt _) x)) :
    Motion H S (F ∘ ρ) := by
  intro f hf
  obtain ⟨d, hd, r, hr⟩ := exists_pull_glValues F hpoly f
  obtain ⟨x, hx, hFx⟩ := hdom f hf
  have : aeval (glValues x) r ≠ 0 := by
    rw [hr]
    exact mul_ne_zero (Int.cast_ne_zero.mpr hd) hFx
  obtain ⟨K, hK, hρ⟩ := h r ⟨x, hx, this⟩
  refine ⟨K, hK, ?_⟩
  filter_upwards [hlift, hρ] with p hlift hp σ
  obtain ⟨a, g, hg, hu⟩ := hp σ
  obtain ⟨y, hy⟩ := hlift g
  refine ⟨a, y, hy.trans (congrArg F hg), ?_⟩
  have heq : aeval (glValues g) r = d * aeval (glValues y) f := by
    apply stdEmbInt_injective
    rw [_root_.map_mul, _root_.map_intCast,
      ← aeval_glValues_map_int, ← aeval_glValues_map_int, hr, hy]
  exact isUnit_of_mul_isUnit_right (heq ▸ hu : IsUnit ((d : ℤ_[p.val.val]) * aeval (glValues y) f))
lemma primes_eventually_rat_mem_stdEmbInt (x : ℚ) :
    ∀ᶠ p : Nat.Primes in cofinite, algebraMap ℚ ℂ x ∈ Set.range (stdEmbInt p.val) := by
  filter_upwards [primes_eventually_padic_le_one (isAlgebraic_algebraMap x (A := ℚ))]
    with p hp
  specialize hp (algebraMap ℚ _)
  refine ⟨⟨_, hp⟩, ?_⟩
  change stdEmb p.val (algebraMap ℚ ℚ_[p.val] ((algebraMap ℚ ℚ) x)) = algebraMap ℚ ℂ x
  simp [eq_ratCast]
lemma primes_eventually_lift_GL (a : GL m ℚ) :
    ∀ᶠ p : Nat.Primes in cofinite, ∃ y, GeneralLinearGroup.map (stdEmbInt p.val) y =
      GeneralLinearGroup.map (algebraMap ℚ ℂ) a := by
  filter_upwards [eventually_all.mpr
    fun i => primes_eventually_rat_mem_stdEmbInt (glEntries a i)] with p hp
  refine exists_GL_map _ (stdEmbInt_injective _) _ fun i => ?_
  rw [glEntries_map]
  exact hp i
lemma Motion.conj (h : Motion G S ρ) (a : GL m ℚ) :
    let F := MulAut.conj (GeneralLinearGroup.map (algebraMap ℚ ℂ) a)
    Motion (G.map F.toMonoidHom) S (F ∘ ρ) := by
  intro F
  apply h.map
  · let Q := C.mapMatrix a.val * mvPolynomialX m m ℚ * C.mapMatrix (a⁻¹).val
    refine ⟨fun i => Q i.1 i.2, fun x i => ?_⟩
    have hC (b : GL m ℚ) : (aeval (glValues x)).mapMatrix (C.mapMatrix b.val) =
        (GeneralLinearGroup.map (algebraMap ℚ ℂ) b).val :=
      Matrix.ext fun i j => aeval_C (glValues x) (b.val i j)
    have hQ : (aeval (glValues x)).mapMatrix Q = (F x).val := by
      unfold Q
      rw [_root_.map_mul, _root_.map_mul, hC, hC,
        show (aeval (glValues x)).mapMatrix (mvPolynomialX m m ℚ) = x.val
          from mvPolynomialX_mapMatrix_aeval ℚ x.val, map_inv]
      rfl
    exact congrArg (fun z => z i.1 i.2) hQ
  · rintro f ⟨-, ⟨x, hx, rfl⟩, hf⟩
    exact ⟨x, hx, hf⟩
  · filter_upwards [Subtype.val_injective.tendsto_cofinite.eventually
      (primes_eventually_lift_GL a)] with p hp x
    obtain ⟨b, hb⟩ := hp
    exact ⟨b * x * b⁻¹, by rw [_root_.map_mul, _root_.map_mul, map_inv, hb]; rfl⟩
lemma Motion.pow_of_dominant (h : Motion G S ρ) (d : ℕ)
    (hdom : ∀ f : MvPolynomial (m × m) ℤ,
      (∃ x ∈ G, aeval (glValues x) f ≠ 0) → ∃ x ∈ G, aeval (glValues (x ^ d)) f ≠ 0) :
    Motion G S (fun t => ρ t ^ d) := by
  apply h.map (· ^ d) _ hdom
  · exact .of_forall fun _ x => ⟨x ^ d, _root_.map_pow _ _ _⟩
  · let Q := mvPolynomialX m m ℚ ^ d
    refine ⟨fun i => Q i.1 i.2, fun x i => ?_⟩
    have hQ : (aeval (glValues x)).mapMatrix Q = (x ^ d).val := by
      unfold Q glValues
      rw [_root_.map_pow, mvPolynomialX_mapMatrix_aeval, Units.val_pow_eq_pow_val]
    exact congrArg (fun z => z i.1 i.2) hQ
theorem exists_modelPoint_pow_specialization
    (s : Set (GL m ℂ)) (f : MvPolynomial (m × m) ℤ) (d : ℕ)
    (hf : ∃ x ∈ s, aeval (glValues (x ^ d)) f ≠ 0) :
    ∃ K : IntermediateField ℚ ℂ, NumberField K ∧
      ∀ᶠ p : Nat.Primes in cofinite, (K →+* ℚ_[p.val]) →
        ∃ y : GL m (ZMod p.val), IsModelPoint s y ∧ aeval (glValues (y ^ d)) f ≠ 0 := by
  obtain ⟨x, hx, hfx⟩ := hf
  let z := aeval (glValues (x ^ d)) f
  let R := Algebra.adjoin ℤ (insert z⁻¹ (Set.range (glEntries x)))
  let ι := R.val.toRingHom
  have hi : Function.Injective ι := Subtype.val_injective
  obtain ⟨a, ha⟩ := exists_GL_map ι hi x (fun i =>
    ⟨⟨_, Algebra.subset_adjoin (Set.mem_insert_of_mem _ ⟨i, rfl⟩)⟩, rfl⟩)
  have hs : IsModelPoint s a := IsModelPoint.of_map ι hi
    (ha.symm ▸ isModelPoint_of_mem hx)
  have hu : IsUnit (aeval (glValues (a ^ d)) f) := by
    refine isUnit_iff_exists_inv.mpr ⟨⟨z⁻¹, Algebra.subset_adjoin (Set.mem_insert ..)⟩, hi ?_⟩
    rw [_root_.map_mul, _root_.map_one, ← aeval_glValues_map_int,
      _root_.map_pow, ha]
    exact mul_inv_cancel₀ hfx
  have hfg : R.FG := Subalgebra.fg_def.mpr
    ⟨_, (Set.finite_range (glEntries x)).insert z⁻¹, rfl⟩
  have := R.fg_iff_finiteType.mp hfg
  obtain ⟨K, hK, h⟩ := exists_padic_specialization R
  refine ⟨K, hK, ?_⟩
  filter_upwards [h] with p hp σ
  obtain ⟨ψ⟩ := hp σ
  let φ := PadicInt.toZMod.comp ψ
  refine ⟨_, hs.map φ, ?_⟩
  rw [← _root_.map_pow, aeval_glValues_map_int]
  exact (hu.map φ).ne_zero
lemma ResidualBoundedIndex.motion_of_dominant (h : ResidualBoundedIndex G S ρ)
    (hdom : ∀ d : ℕ, d ≠ 0 → ∀ f : MvPolynomial (m × m) ℤ,
      (∃ x ∈ G, aeval (glValues x) f ≠ 0) → ∃ x ∈ G, aeval (glValues (x ^ d)) f ≠ 0) :
    Motion G S ρ := by
  obtain ⟨d, hd⟩ := h
  intro f hf
  obtain ⟨K, hK, h⟩ := exists_modelPoint_pow_specialization G f d.factorial
    (hdom d.factorial (Nat.factorial_ne_zero _) f hf)
  refine ⟨K, hK, ?_⟩
  filter_upwards [Subtype.val_injective.tendsto_cofinite.eventually h, hd]
    with p hp hdp σ
  obtain ⟨y, hy, hy'⟩ := hp σ
  obtain ⟨ambient, image, ha, -, hi, hl⟩ := hdp
  have hym : y ^ d.factorial ∈ image := (Subgroup.pow_mem_of_relIndex_ne_zero_of_dvd
    Subgroup.index_ne_zero_of_finite (ha _ hy)
    (fun m hm hmi => Nat.dvd_factorial hm (hmi.trans hi))).1
  obtain ⟨a, g, hg, hg'⟩ := hl _ hym
  refine ⟨a, g, hg, ?_⟩
  rw [← IsLocalRing.notMem_maximalIdeal, ← PadicInt.ker_toZMod]
  rwa [← hg', aeval_glValues_map_int] at hy'
end OAI.NumberTheory.Transcendence.Groups
end
end

-- Drive.Operations
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Drive
open Matrix Groups
variable {Q : Prop} {K L : IntermediateField ℚ ℂ} {ι J : Type}
variable [DecidableEq ι] [Fintype ι] [DecidableEq J] [Fintype J]
variable {δ : ι → Type} [∀ i, DecidableEq (δ i)] [∀ i, Fintype (δ i)]
public instance [IsEmpty ι] : Subsingleton (Vertex K ι) :=
  ⟨fun _ _ => Vertex.ext (Subsingleton.elim ..) (MonoidHom.ext fun _ => Subsingleton.elim ..)⟩
lemma Vertex.continuous_galMod (V : Vertex K ι) (hv : Continuous V.gal) (n : ℕ) [NeZero n] :
    Continuous (V.galMod n) :=
  (ZHat.continuous_mod n).generalLinearGroup_map.comp hv
public def Vertex.baseChange (V : Vertex K ι) (h : K ≤ L) : Vertex L ι where
  P := V.P
  gal := V.gal.comp (Subgroup.inclusion (GK_antitone h))
@[simp]
lemma Vertex.baseChange_P (V : Vertex K ι) (h : K ≤ L) :
    (V.baseChange h).P = V.P := rfl
@[simp]
lemma Vertex.baseChange_gal (V : Vertex K ι) (h : K ≤ L) (σ : GK L) :
    (V.baseChange h).gal σ = V.gal (Subgroup.inclusion (GK_antitone h) σ) := rfl
lemma Vertex.continuous_gal_baseChange {V : Vertex K ι} (hv : Continuous V.gal) (h : K ≤ L) :
    Continuous (V.baseChange h).gal :=
  hv.comp (continuous_subtype_val.subtype_mk _)
public def Deck.baseChange {n : ℕ} (D : Deck K ι n) (h : K ≤ L) : Deck L ι n :=
  { D with gal := D.gal.comp (Subgroup.inclusion (GK_antitone h)) }
lemma Vertex.HasDecks.baseChange {V : Vertex K ι} {k c : ℕ}
    (hv : V.HasDecks Q k c) (h : K ≤ L) :
    (V.baseChange h).HasDecks Q k c := by
  intro n A _ hn hA
  obtain ⟨D, hd⟩ := hv hn hA
  refine ⟨D.baseChange h, {
    quant := hd.quant
    card := hd.card
    small := hd.small
    frame_gal := fun σ => hd.frame_gal (Subgroup.inclusion (GK_antitone h) σ)
    frame_move := hd.frame_move
    move_add := hd.move_add
    gate := ?_
  }⟩
  intro J _ _ d m ρ hd' hm ht hρ
  obtain ⟨G⟩ := hd.gate hd' hm ht hρ
  exact ⟨{ G with invariant := fun a σ => G.invariant a (Subgroup.inclusion (GK_antitone h) σ) }⟩
lemma Vertex.Ready.baseChange {V : Vertex K ι} (hv : V.Ready Q) (h : K ≤ L) :
    (V.baseChange h).Ready Q := by
  intro k
  obtain ⟨c,hc,hv'⟩ := hv k
  exact ⟨c,hc,hv'.baseChange h⟩
namespace Vertex
public def unit (K : IntermediateField ℚ ℂ) (ι : Type) [DecidableEq ι] [Fintype ι] :
    Vertex K ι where
  P := 1
  gal := 1
@[simp] lemma unit_P : (unit K ι).P = 1 := rfl
@[simp] lemma unit_gal (σ : GK K) : (unit K ι).gal σ = 1 := rfl
public def reindex (V : Vertex K ι) (e : ι ≃ J) : Vertex K J where
  P := glReindex e V.P
  gal := (glReindex e).toMonoidHom.comp V.gal
public def sum (V : Vertex K ι) (W : Vertex K J) : Vertex K (ι ⊕ J) where
  P := glSum (V.P, W.P)
  gal := glSum.comp (V.gal.prod W.gal)
public def sigma (V : ∀ i, Vertex K (δ i)) : Vertex K (Σ i, δ i) where
  P := glBlock fun i => (V i).P
  gal := glBlock.comp (MonoidHom.pi fun i => (V i).gal)
public def copies (J : Type) [DecidableEq J] [Fintype J] (V : Vertex K ι) : Vertex K (J × ι) where
  P := glCopies J V.P
  gal := (glCopies J).comp V.gal
section
variable (V : Vertex K ι) (W : Vertex K J)
@[simp] lemma sum_P :
    (V.sum W).P = glSum (V.P, W.P) := rfl
@[simp] lemma sum_gal (σ : GK K) :
    (V.sum W).gal σ = glSum (V.gal σ, W.gal σ) := rfl
@[simp] lemma sum_galMod (n : ℕ) [NeZero n] (σ : GK K) :
    (V.sum W).galMod n σ = glSum (V.galMod n σ, W.galMod n σ) :=
  map_glSum _ _ _
end
section
variable (V : ∀ i, Vertex K (δ i))
@[simp] lemma sigma_P :
    (sigma V).P = glBlock (fun i => (V i).P) := rfl
@[simp] lemma sigma_gal (σ : GK K) :
    (sigma V).gal σ = glBlock (fun i => (V i).gal σ) := rfl
@[simp] lemma sigma_galMod (n : ℕ) [NeZero n] (σ : GK K) :
    (sigma V).galMod n σ = glBlock (fun i => (V i).galMod n σ) :=
  map_glBlock _ _
end
section
variable (V : Vertex K ι)
@[simp] lemma copies_P :
    (V.copies J).P = glCopies J (V.P) := rfl
@[simp] lemma copies_gal (σ : GK K) :
    (V.copies J).gal σ = glCopies J (V.gal σ) := rfl
@[simp] lemma copies_galMod (n : ℕ) [NeZero n] (σ : GK K) :
    (V.copies J).galMod n σ = glCopies J (V.galMod n σ) :=
  map_glCopies _ _ _
end
section
variable (V : Vertex K ι) (e : ι ≃ J)
@[simp] lemma reindex_P :
    (V.reindex e).P = glReindex e (V.P) := rfl
@[simp] lemma reindex_gal (σ : GK K) :
    (V.reindex e).gal σ = glReindex e (V.gal σ) := rfl
@[simp] lemma reindex_galMod (n : ℕ) [NeZero n] (σ : GK K) :
    (V.reindex e).galMod n σ = glReindex e (V.galMod n σ) :=
  rfl
end
lemma continuous_gal_reindex {V : Vertex K ι} (hv : Continuous V.gal) (e : ι ≃ J) :
    Continuous (V.reindex e).gal :=
  (continuous_glReindex e).comp hv
lemma continuous_gal_sum {V : Vertex K ι} {W : Vertex K J}
    (hv : Continuous V.gal) (hw : Continuous W.gal) :
    Continuous (V.sum W).gal :=
  continuous_glSum.comp (hv.prodMk hw)
lemma continuous_gal_sigma {V : ∀ i, Vertex K (δ i)} (hv : ∀ i, Continuous (V i).gal) :
    Continuous (sigma V).gal :=
  continuous_glBlock.comp (continuous_pi hv)
lemma continuous_gal_copies {V : Vertex K ι} (hv : Continuous V.gal) :
    Continuous (V.copies J).gal :=
  (continuous_glCopies J).comp hv
lemma sigma_split (V : ∀ i, Vertex K (δ i)) (i : ι) :
    (sigma V).reindex (blockSplit δ i) =
      (V i).sum (sigma (fun j : {j // j ≠ i} => V j)) :=
  Vertex.ext (glBlock_split _ _) (MonoidHom.ext fun _ => glBlock_split _ _)
lemma copies_eq_sigma (V : Vertex K ι) :
    V.copies J = (sigma fun _ : J => V).reindex (Equiv.sigmaEquivProd J ι) :=
  Vertex.ext (glCopies_eq_block _ _) (MonoidHom.ext fun _ => glCopies_eq_block _ _)
@[simp]
lemma reindex_symm_reindex (V : Vertex K ι) (e : ι ≃ J) :
    (V.reindex e).reindex e.symm = V :=
  Vertex.ext ((glReindex _).symm_apply_apply _) (MonoidHom.ext fun _ => (glReindex _).symm_apply_apply _)
end Vertex
public class Closure : Prop where
  empty {Q : Prop} {K : IntermediateField ℚ ℂ} {ι : Type} [DecidableEq ι] [Fintype ι]
      [IsEmpty ι] (V : Vertex K ι) : V.Ready Q
  sum {Q : Prop} {K : IntermediateField ℚ ℂ} {ι J : Type}
      [DecidableEq ι] [Fintype ι] [DecidableEq J] [Fintype J]
      {V : Vertex K ι} {W : Vertex K J} :
      V.Ready Q → W.Ready Q → (V.sum W).Ready Q
  reindex {Q : Prop} {K : IntermediateField ℚ ℂ} {ι J : Type}
      [DecidableEq ι] [Fintype ι] [DecidableEq J] [Fintype J]
      {V : Vertex K ι} :
      V.Ready Q → ∀ e : ι ≃ J, (V.reindex e).Ready Q
namespace Vertex.Ready
variable [Closure]
lemma sum {V : Vertex K ι} {W : Vertex K J} (hv : V.Ready Q) (hw : W.Ready Q) :
    (V.sum W).Ready Q := Closure.sum hv hw
lemma reindex {V : Vertex K ι} (hv : V.Ready Q) (e : ι ≃ J) :
    (V.reindex e).Ready Q := Closure.reindex hv e
lemma sigma {V : ∀ i, Vertex K (δ i)} (hv : ∀ i, (V i).Ready Q) :
    (Vertex.sigma V).Ready Q := by
  induction h : Fintype.card ι using Nat.strong_induction_on generalizing ι with
  | h n ih =>
    cases isEmpty_or_nonempty ι
    · exact Closure.empty _
    · obtain ⟨i⟩ := ‹Nonempty ι›
      rw [← Vertex.reindex_symm_reindex (Vertex.sigma V) (blockSplit δ i), Vertex.sigma_split]
      apply reindex
      apply sum (hv i)
      refine ih _ ?_ (fun j => hv j) rfl
      rw [← h]
      exact Fintype.card_subtype_lt (x := i) (by simp)
variable (J) in
lemma copies {V : Vertex K ι} (hv : V.Ready Q) :
    (V.copies J).Ready Q := by
  rw [Vertex.copies_eq_sigma]
  exact reindex (sigma (fun _ => hv)) _
end Vertex.Ready
end OAI.NumberTheory.Transcendence.Drive
end
end
end

-- Exponential.Displacement.Cancel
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

-- Groups.Affine.Basic
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Groups
open Set Topology TopologicalSpace
noncomputable local instance (priority := high) _lhinst_0ccb_zariski_1 : (X : Type) → [OAI.NumberTheory.Transcendence.Groups.Preaffine X] → TopologicalSpace.{0} X := @_root_.OAI.NumberTheory.Transcendence.Groups.zariski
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
end OAI.NumberTheory.Transcendence.Groups
end
end

-- Drive.Algebra
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence
open Matrix Groups
open scoped MvPolynomialNorm
namespace AGL
variable {ι J : Type*} {d : J → Type*}
variable [DecidableEq ι] [Fintype ι] [DecidableEq J] [Fintype J]
variable [∀ j, DecidableEq (d j)] [∀ j, Fintype (d j)]
variable {R S : Type*} [CommRing R] [CommRing S]
variable (e : (Σ j, d j) ≃ ι)
public def vecBlock : (∀ j, d j → R) →+ (ι → R) where
  toFun x i := x (e.symm i).1 (e.symm i).2
  map_zero' := rfl
  map_add' _ _ := rfl
omit [DecidableEq ι] [Fintype ι] [DecidableEq J] [Fintype J]
    [∀ j, DecidableEq (d j)] [∀ j, Fintype (d j)] in
lemma vecBlock_apply (x : ∀ j, d j → R) (j : J) (i : d j) :
    vecBlock e x (e ⟨j,i⟩) = x j i :=
  congrArg (fun p : Σ j, d j => x p.1 p.2) (e.symm_apply_apply _)
lemma block_mulVec (g : ∀ j, GL (d j) R) (x : ∀ j, d j → R) :
    (glReindex e (glBlock g)).val *ᵥ vecBlock e x =
      vecBlock e (fun j => (g j).val *ᵥ x j) := by
  funext i
  obtain ⟨⟨j,i⟩, rfl⟩ := e.surjective i
  rw [vecBlock_apply, glReindex_val, glBlock_val, reindex_apply, submatrix_mulVec_equiv,
    Function.comp_apply, Equiv.symm_apply_apply, Equiv.symm_symm,
    mulVec, dotProduct, Fintype.sum_sigma]
  rw [Fintype.sum_eq_single j _]
  · simp [vecBlock_apply, mulVec, dotProduct]
  · intro k hk
    simp [blockDiagonal'_apply_ne _ _ _ hk.symm]
public def block : (∀ j, AGL (d j) R) →* AGL ι R where
  toFun g := ⟨glReindex e (glBlock fun j => (g j).lin), vecBlock e fun j => (g j).offset⟩
  map_one' := by
    apply AGL.ext
    · change glReindex e (glBlock 1) = 1
      rw [map_one, map_one]
    · rfl
  map_mul' g h := by
    apply AGL.ext
    · exact map_mul ((glReindex e).toMonoidHom.comp glBlock)
        (fun j => (g j).lin) (fun j => (h j).lin)
    · simp only [offset_mul, act, block_mulVec]
      rfl
lemma block_linear (g : ∀ j, GL (d j) R) :
    block e (fun j => linear (g j)) = linear (glReindex e (glBlock g)) := rfl
lemma block_shift (x : ∀ j, d j → R) :
    block e (fun j => shift (x j)) = shift (vecBlock e x) :=
  AGL.ext (map_one ((glReindex e).toMonoidHom.comp glBlock)) rfl
lemma shift_eq_block (x : ι → R) :
    shift x = block e (fun j => shift (fun i => x (e ⟨j,i⟩))) := by
  rw [block_shift]
  exact congrArg shift (funext fun i => congrArg x (e.apply_symm_apply i).symm)
lemma map_block (f : R →+* S) (g : ∀ j, AGL (d j) R) :
    map f (block e g) = block e (fun j => map f (g j)) := by
  apply AGL.ext
  · change GeneralLinearGroup.map f (glReindex e (glBlock fun j => (g j).lin)) = _
    rw [map_glReindex, map_glBlock]
    rfl
  · rfl
lemma coord_block (z : Coord ι) :
    (∀ g : ∀ j, AGL (d j) R, (block e g).coord z = 0) ∨
    ∃ j z', ∀ g : ∀ j, AGL (d j) R, (block e g).coord z = (g j).coord z' := by
  cases z with
  | lin i i' =>
    obtain ⟨⟨j,i⟩,rfl⟩ := e.surjective i
    obtain ⟨⟨k,i'⟩,rfl⟩ := e.surjective i'
    rcases eq_or_ne j k with rfl|h
    · exact .inr ⟨j, .lin i i', by simp [block]⟩
    · exact .inl (by simp [block, blockDiagonal'_apply_ne _ _ _ h])
  | linInv i i' =>
    obtain ⟨⟨j,i⟩,rfl⟩ := e.surjective i
    obtain ⟨⟨k,i'⟩,rfl⟩ := e.surjective i'
    rcases eq_or_ne j k with rfl|h
    · refine .inr ⟨j, .linInv i i', fun g => ?_⟩
      rw [coord, ← lin_inv, ← map_inv]
      simp [block]
    · refine .inl fun g => ?_
      rw [coord, ← lin_inv, ← map_inv]
      simp [block, blockDiagonal'_apply_ne _ _ _ h]
  | offset i =>
    exact .inr ⟨_, .offset (e.symm i).2, fun _ => rfl⟩
  | offsetInv i =>
    refine .inr ⟨_, .offsetInv (e.symm i).2, fun g => ?_⟩
    rw [coord, ← map_inv]
    rfl
public def onBlock (j : J) : AGL (d j) R →* AGL ι R :=
  (block e).comp (MonoidHom.mulSingle (fun i => AGL (d i) R) j)
lemma onBlock_eq (j : J) (g : AGL (d j) R) :
    onBlock e j g = block e (Pi.mulSingle j g) := rfl
lemma coord_one (z : Coord ι) :
    (1 : AGL ι R).coord z = 0 ∨ (1 : AGL ι R).coord z = 1 := by
  cases z <;> simp [one_apply] <;> tauto
lemma coord_onBlock (j : J) (z : Coord ι) :
    (∀ g : AGL (d j) R, (onBlock e j g).coord z = 0) ∨
    (∀ g : AGL (d j) R, (onBlock e j g).coord z = 1) ∨
    ∃ z', ∀ g : AGL (d j) R, (onBlock e j g).coord z = g.coord z' := by
  simp only [onBlock_eq]
  obtain h | ⟨i, z', h⟩ := coord_block (R := R) e z
  · exact .inl fun _ => h _
  · simp only [h]
    rcases eq_or_ne i j with rfl|hne
    · exact .inr (.inr ⟨z', by simp⟩)
    · simpa [hne] using (coord_one (R := R) z').imp_right Or.inl
end AGL
namespace Drive
section
variable {α β σ τ : Type*} {d : ℕ}
open MvPolynomial
public def Representable (coord : α → σ → ℂ) (d : ℕ) (f : α → ℂ) : Prop :=
  ∃ p : MvPolynomial σ ℤ, p.totalDegree ≤ d ∧ ‖p‖ ≤ Real.exp d ∧
    ∀ x, aeval (coord x) p = f x
variable {coord : α → σ → ℂ} {coord' : β → τ → ℂ} {f : α → ℂ}
lemma Representable.restrict (hf : Representable coord d f) (g : β → α)
    (hg : ∀ i, (∀ y, coord (g y) i = 0) ∨ (∀ y, coord (g y) i = 1) ∨
      ∃ j, ∀ y, coord (g y) i = coord' y j) :
    Representable coord' d (f ∘ g) := by
  have H (i) : ∃ p : MvPolynomial τ ℤ, p.totalDegree ≤ 1 ∧ ‖p‖ ≤ 1 ∧
      ∀ y, aeval (coord' y) p = coord (g y) i := by
    rcases hg i with h|h|⟨j,h⟩
    · exact ⟨0, by simp [h]⟩
    · exact ⟨1, by simp [h]⟩
    · exact ⟨X j, by simp [h]⟩
  choose p hd hn hp using H
  obtain ⟨q,dq,nq,hq⟩ := hf
  exact ⟨bind₁ p q, le_trans (by simpa using totalDegree_bind₁_le hd q) dq,
    (norm_bind₁_le hn q).trans nq, fun y => by simp [aeval_bind₁, hp, hq]⟩
lemma Representable.bound (hf : Representable coord d f) {x : α} {b : ℝ}
    (hb : 0 ≤ b) (hx : ∀ i, ‖coord x i‖ ≤ Real.exp b) :
    ‖f x‖ ≤ Real.exp (d * (1 + b)) := by
  obtain ⟨p,hd,hn,hp⟩ := hf
  have hb' := Real.one_le_exp hb
  have hi (z : ℤ) : ‖algebraMap ℤ ℂ z‖ ≤ ‖z‖ := by simp [Int.norm_eq_abs]
  rw [← hp, mul_add, mul_one, Real.exp_add, Real.exp_nat_mul]
  exact (norm_eval₂Hom_le_pow hi hb' hx p).trans (mul_le_mul hn
    (pow_le_pow_right₀ hb' hd) (by positivity) (by positivity))
lemma Representable.integral (hf : Representable coord d f) {x : α} (z : σ → ℤ)
    (hx : ∀ i, (z i : ℂ) = coord x i) :
    ∃ w : ℤ, (w:ℂ) = f x := by
  obtain ⟨p,_,_,hp⟩ := hf
  refine ⟨aeval z p, ?_⟩
  rw [← hp]
  change (algebraMap ℤ ℂ) ((aeval z) p) = _
  rw [map_aeval, show (fun i => algebraMap ℤ ℂ (z i)) = coord x from funext hx]
  rfl
end
variable {K : IntermediateField ℚ ℂ}
variable {ι J W : Type} {d : J → Type}
variable [DecidableEq ι] [Fintype ι] [DecidableEq J] [Fintype J] [DecidableEq W] [Fintype W]
variable [∀ j, DecidableEq (d j)] [∀ j, Fintype (d j)]
variable (e : (Σ j, d j) ≃ ι)
section
variable {ρ : AGL ι ℂ →* Matrix W W ℂ} {D : ℕ}
lemma smallRep_iff :
    SmallRep D ρ ↔
      (Fintype.card W : ℝ) ≤ Real.exp D ∧
      ∀ i j, Representable AGL.coord D (fun g => ρ g i j) := by
  simp only [Representable, MvPolynomial.norm_eq_sum]
  exact ⟨fun h => ⟨h.card, h.polynomial⟩, fun ⟨h,h'⟩ => ⟨h,h'⟩⟩
lemma SmallRep.onBlock (h : SmallRep D ρ) (j : J) :
    SmallRep D (ρ.comp (AGL.onBlock e j)) :=
  smallRep_iff.mpr ⟨h.card, fun i k =>
    ((smallRep_iff.mp h).2 i k).restrict _ (AGL.coord_onBlock e j)⟩
lemma SmallRep.bound (h : SmallRep D ρ) {g : AGL ι ℂ} {b : ℝ}
    (hb : 0 ≤ b) (hg : ∀ z, ‖g.coord z‖ ≤ Real.exp b) :
    MatrixApprox.MatSmall (D * (1+b)) (ρ g) := fun i j =>
  ((smallRep_iff.mp h).2 i j).bound hb hg
lemma SmallRep.bound_shift (h : SmallRep D ρ) {x : ι → ℂ} {b : ℝ}
    (hb : 0 ≤ b) (hx : ∀ i, ‖x i‖ ≤ Real.exp b) :
    MatrixApprox.MatSmall (D * (1+b)) (ρ (AGL.shift x)) := by
  apply h.bound hb
  intro z
  cases z with
  | offset i => exact hx i
  | offsetInv i => simpa [AGL.offset_inv] using hx i
  | lin i j | linInv i j =>
    by_cases h : i = j
    · simpa [h] using Real.one_le_exp hb
    · simpa [one_apply, h] using Real.exp_nonneg b
lemma SmallRep.integral (h : SmallRep D ρ) (g : AGL ι ℤ) :
    ∃ M : Matrix W W ℤ,
      M.map (Int.castRingHom ℂ) = ρ (AGL.map (Int.castRingHom _) g) := by
  have H (i j) : ∃ z : ℤ, (z:ℂ) = ρ (AGL.map (Int.castRingHom _) g) i j :=
    ((smallRep_iff.mp h).2 i j).integral g.coord
      (fun z => (congrFun (AGL.coord_map (Int.castRingHom ℂ) g) z).symm)
  choose M hM using H
  exact ⟨Matrix.of M, Matrix.ext hM⟩
end
lemma Vertex.bound_shift (V : Vertex K ι) :
    ∃ c : ℝ, 1 ≤ c ∧
      ∀ {W : Type} [DecidableEq W] [Fintype W] {ρ : AGL ι ℂ →* Matrix W W ℂ}
        {D A : ℕ}, SmallRep D ρ → ∀ a : Cube ι A,
          MatrixApprox.MatSmall (D * (1 + c * A)) (ρ (V.dR (AGL.shift a.1))) := by
  obtain ⟨c,hc⟩ := (Set.finite_range (fun i => ∑ j, ‖V.P.val i j‖)).bddAbove
  have c0 : 0 ≤ max 1 c := zero_le_one.trans (le_max_left ..)
  refine ⟨_, le_max_left 1 c, ?_⟩
  intro W _ _ ρ D A h a
  rw [Vertex.dR_shift]
  apply h.bound_shift (by positivity)
  intro i
  rw [mulVec, dotProduct]
  calc
    _ ≤ ∑ j, ‖V.P.val i j‖ * A := (norm_sum_le ..).trans
      (Finset.sum_le_sum fun j _ => by
        rw [norm_mul, Complex.norm_intCast, ← Int.cast_abs, ← Nat.cast_natAbs]
        exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (a.2 j)) (norm_nonneg _))
    _ ≤ max 1 c * A := by
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right ((hc (Set.mem_range_self i)).trans
        (le_max_right ..)) (by positivity)
    _ ≤ _ := (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
namespace Vertex
public def block (V : ∀ j, Vertex K (d j)) : Vertex K ι :=
  (sigma V).reindex e
variable (V : ∀ j, Vertex K (d j))
lemma block_galMod (n : ℕ) [NeZero n] (σ : GK K) :
    (block e V).galMod n σ = glReindex e (glBlock fun j => (V j).galMod n σ) := by
  simp [block]
lemma block_dR (g : ∀ j, AGL (d j) ℤ) :
    (block e V).dR (AGL.block e g) =
      AGL.block e (fun j => (V j).dR (g j)) := by
  let p := fun j => AGL.linear (V j).P
  have hp : AGL.linear (block e V).P = AGL.block e p :=
    (AGL.block_linear e _).symm
  change AGL.linear _ * AGL.map _ _ * (AGL.linear _)⁻¹ = _
  rw [hp, AGL.map_block, ← map_inv, ← map_mul, ← map_mul]
  rfl
lemma onBlock_dR (j : J) (g : AGL (d j) ℤ) :
    (block e V).dR (AGL.onBlock e j g) = AGL.onBlock e j ((V j).dR g) := by
  rw [AGL.onBlock_eq, block_dR, AGL.onBlock_eq]
  congr 1
  funext k
  rcases eq_or_ne k j with rfl|h
  · simp
  · simp [h]
end Vertex
omit [DecidableEq ι] [Fintype ι] [∀ j, DecidableEq (d j)] [∀ j, Fintype (d j)] in
section
variable {A : ℕ}
public def Cube.project (a : Cube ι A) (j : J) : Cube (d j) A :=
  ⟨fun i => a.1 (e ⟨j,i⟩), fun _ => a.2 _⟩
public def Cube.part (a : Cube ι A) (j : J) : ι → ℤ :=
  AGL.vecBlock e (Pi.single j (a.project e j).1)
lemma Cube.sum_part (a : Cube ι A) :
    ∑ j, a.part e j = a.1 := by
  unfold part
  rw [← map_sum, Finset.univ_sum_single (fun j => (a.project e j).1)]
  funext i
  obtain ⟨⟨j,i⟩, rfl⟩ := e.surjective i
  rw [AGL.vecBlock_apply]
  rfl
end
lemma Cube.shift_part {A : ℕ} (a : Cube ι A) (j : J) :
    AGL.shift (a.part e j) = AGL.onBlock e j (AGL.shift (a.project e j).1) := by
  rw [part, AGL.onBlock_eq, ← AGL.block_shift]
  congr 1
  funext i
  rcases eq_or_ne i j with rfl|h
  · simp
  · simp [h]
lemma closure_of_block
    (h : ∀ {Q : Prop} {K : IntermediateField ℚ ℂ}
      {ι J : Type} {d : J → Type} [DecidableEq ι] [Fintype ι]
      [DecidableEq J] [Fintype J] [∀ j, DecidableEq (d j)] [∀ j, Fintype (d j)]
      (e : (Σ j, d j) ≃ ι) (V : ∀ j, Vertex K (d j)),
        (∀ j, (V j).Ready Q) → (Vertex.block e V).Ready Q) : Closure := by
  constructor
  · intro Q K ι _ _ _ V
    let f : (Σ _ : Empty, ι) ≃ ι := Equiv.equivOfIsEmpty _ _
    rw [Subsingleton.elim V (Vertex.block f (fun _ => V))]
    exact h _ _ (fun j => j.elim)
  · intro Q K ι J dι fι dJ fJ V W hv hw
    let d (b : Bool) := bif b then J else ι
    let _ : ∀ b, DecidableEq (d b) := Bool.rec dι dJ
    let _ : ∀ b, Fintype (d b) := Bool.rec fι fJ
    let f : (Σ b, d b) ≃ ι ⊕ J := (Equiv.sumEquivSigmaBool ..).symm
    let X : ∀ b, Vertex K (d b) := Bool.rec V W
    have he : V.sum W = Vertex.block f X := by
      apply Vertex.ext
      · apply Units.ext
        apply Matrix.ext
        rintro (i|i) (j|j) <;> rfl
      · apply MonoidHom.ext
        intro σ
        apply Units.ext
        apply Matrix.ext
        rintro (i|i) (j|j) <;> rfl
    rw [he]
    exact h f X (by rintro (_|_); exact hv; exact hw)
  · intro Q K ι J _ _ _ _ V hv e
    let f : (Σ _ : Unit, ι) ≃ J :=
      (Equiv.sigmaEquivProd Unit ι).trans ((Equiv.uniqueProd ι Unit).trans e)
    have he : V.reindex e = Vertex.block f (fun _ => V) := by
      apply Vertex.ext
      · apply Units.ext
        apply Matrix.ext
        intro i j
        rfl
      · apply MonoidHom.ext
        intro σ
        apply Units.ext
        apply Matrix.ext
        intro i j
        rfl
    rw [he]
    exact h f _ (fun _ => hv)
end Drive
end OAI.NumberTheory.Transcendence
end
end
end

-- Groups.Affine.Rational
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Groups
open Set
open scoped TensorProduct
variable {X : Type} [HasSigma X] {K : Type} [Field K] [Algebra K ℂ]
variable {s : Set X} {ι : Type}
theorem DefinedOver.mem_span_iff (hs : DefinedOver K s)
    {f : s → ℂ} (hf : RationalOn K f)
    {u : Set (s → ℂ)} (hu : ∀ g ∈ u, RationalOn K g) :
    f ∈ Submodule.span ℂ u ↔ f ∈ Submodule.span K u := by
  refine ⟨fun h => ?_, fun h => Submodule.span_subset_span K ℂ u h⟩
  obtain ⟨b, hb, e, li⟩ := exists_linearIndependent ℂ u
  rw [← e, ← Subtype.range_val (s := b)] at h
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp h
  rw [Finsupp.sum] at hc
  rw [← hc]
  refine Submodule.sum_mem _ fun i hi => ?_
  have hci : IsRationalPoint K (c i) := by
    intro σ hσ
    apply sub_eq_zero.mp
    refine linearIndependent_iff'.mp li _ (fun j => σ (c j) - c j) ?_ i hi
    simp_rw [sub_smul, Finset.sum_sub_distrib]
    rw [hc, sub_eq_zero]
    funext x
    let y : s := ⟨_, hs σ.symm hσ.symm x.prop⟩
    have hy : twist σ y.val = x.val := twist_twist_symm ..
    rw [← hf.twist_eq hσ hy, ← hc]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, twist_complex, map_sum, map_mul]
    apply Finset.sum_congr rfl
    intro j _
    rw [← (hu _ (hb j.prop)).twist_eq hσ hy]
    rfl
  obtain ⟨a, ha⟩ := isRationalPoint_iff.mp hci
  rw [← ha, algebraMap_smul]
  exact Submodule.smul_mem _ _ (Submodule.subset_span (hb i.prop))
theorem DefinedOver.linearIndependent_iff (hs : DefinedOver K s)
    {f : ι → s → ℂ} (hf : ∀ i, RationalOn K (f i)) :
    LinearIndependent ℂ f ↔ LinearIndependent K f := by
  simp only [linearIndependent_iff_notMem_span]
  refine forall_congr' fun i => not_congr (hs.mem_span_iff (hf i) ?_)
  rintro _ ⟨j,-,rfl⟩
  exact hf j
theorem DefinedOver.mem_adjoin_iff (hs : DefinedOver K s)
    {f : s → ℂ} (hf : RationalOn K f)
    {u : Set (s → ℂ)} (hu : ∀ g ∈ u, RationalOn K g) :
    f ∈ Algebra.adjoin ℂ u ↔ f ∈ Algebra.adjoin K u := by
  rw [← Subalgebra.mem_toSubmodule, ← Subalgebra.mem_toSubmodule (Algebra.adjoin K u),
    Algebra.adjoin_eq_span, Algebra.adjoin_eq_span]
  apply hs.mem_span_iff hf
  intro g hg
  exact Submonoid.closure_induction hu (rationalOn_const isRationalPoint_one)
    (fun _ _ _ _ ha hb => ha.mul hb) hg
theorem eq_zero_of_conjugates {c : ι → ℂ} (li : LinearIndependent K c)
    {I : Finset ι} {a : ι → ℂ}
    (h : ∀ σ : GalC, Fixes σ K → ∑ i ∈ I, σ (c i) * a i = 0) :
    ∀ i ∈ I, a i = 0 := by
  let s := {x | ∃ σ : GalC, Fixes σ K ∧ twist σ c = x}
  have hs : DefinedOver K s := by
    rintro τ hτ _ ⟨σ,hσ,rfl⟩
    exact ⟨σ.trans τ, hσ.trans hτ, twist_trans ..⟩
  let x : s := ⟨c, .refl _, .refl _, twist_refl c⟩
  let f (i : ι) (y : s) := y.val i
  have lf : LinearIndependent ℂ f :=
    (hs.linearIndependent_iff (fun _ _ _ _ _ _ => rfl)).mpr
      (LinearIndependent.of_comp (LinearMap.proj x) li)
  refine linearIndependent_iff'.mp lf I a ?_
  funext y
  obtain ⟨_, σ, hσ, rfl⟩ := y
  simpa [Finset.sum_apply, f, mul_comm] using h σ hσ
theorem DefinedOver.eq_zero_of_sum (hs : DefinedOver K s)
    {I : Finset ι} {c : ι → ℂ} (li : LinearIndependent K c)
    {f : ι → s → ℂ} (hf : ∀ i, RationalOn K (f i))
    (h : ∀ x, ∑ i ∈ I, c i * f i x = 0) :
    ∀ i ∈ I, f i = 0 := by
  intro i hi
  funext x
  refine eq_zero_of_conjugates li (a := fun j => f j x) ?_ i hi
  intro σ hσ
  let y : s := ⟨_, hs σ.symm hσ.symm x.prop⟩
  have hy : twist σ y.val = x.val := twist_twist_symm ..
  simp_rw [← fun j => (hf j).twist_eq hσ hy, twist_complex,
    ← map_mul, ← map_sum, h, map_zero]
theorem twist_mv_aeval {σ : GalC} (h : Fixes σ K) (x : ι → ℂ) (p : MvPolynomial ι K) :
    twist σ (MvPolynomial.aeval x p) = MvPolynomial.aeval (twist σ x) p :=
  MvPolynomial.comp_aeval_apply x h.algEquiv.toAlgHom p
theorem EquivariantOver.mv_aeval {g : X → ι → ℂ}
    (hg : EquivariantOver K g) (p : MvPolynomial ι K) :
    EquivariantOver K (fun x => MvPolynomial.aeval (g x) p) := by
  intro σ h x
  rw [twist_mv_aeval h, hg σ h]
theorem RationalOn.mv_aeval {g : s → ι → ℂ}
    (hg : RationalOn K g) (p : MvPolynomial ι K) :
    RationalOn K (fun x => MvPolynomial.aeval (g x) p) :=
  (equivariantOver_id.mv_aeval p).comp_rationalOn hg
variable [Preaffine X]
theorem mem_rcoords_iff {f : s → ℂ} :
    f ∈ rcoords K s ↔ Regular f ∧ RationalOn K f := by rw [regular_iff]; rfl
theorem Regular.mem_rcoords {f : s → ℂ} (hf : Regular f) (hr : RationalOn K f) :
    f ∈ rcoords K s := mem_rcoords_iff.mpr ⟨hf, hr⟩
theorem regular_rcoord (f : rcoords K s) : Regular f.val :=
  (mem_rcoords_iff.mp f.prop).1
theorem rationalOn_rcoord (f : rcoords K s) : RationalOn K f.val := f.prop.2
public def Regular.rcoord {f : s → ℂ} (hf : Regular f) (hr : RationalOn K f) : rcoords K s :=
  ⟨f, hf.mem_rcoords hr⟩
@[simp] theorem Regular.rcoord_val {f : s → ℂ} (hf : Regular f) (hr : RationalOn K f) :
    (hf.rcoord hr).val = f := rfl
theorem rcoords_complex : rcoords ℂ s = coords s := by
  ext
  simp [mem_rcoords_iff, regular_iff]
public def rcoordsMap (K : Type) [Field K] [Algebra K ℂ] (s : Set X) :
    rcoords K s →ₐ[K] coords s :=
  (rcoords K s).val.codRestrict ((coords s).restrictScalars K) (fun f => f.prop.1)
@[simp] theorem rcoordsMap_val (f : rcoords K s) :
    (rcoordsMap K s f).val = f.val := rfl
theorem rcoordsMap_injective : Function.Injective (rcoordsMap K s) :=
  fun _ _ h => Subtype.ext (congrArg (fun f : coords s => f.val) h)
public def rpoint (K : Type) [Field K] [Algebra K ℂ] (x : s) :
    rcoords K s →ₐ[K] ℂ :=
  ((point x).restrictScalars K).comp (rcoordsMap K s)
@[simp] theorem rpoint_apply (x : s) (f : rcoords K s) : rpoint K x f = f.val x := rfl
theorem rcoord_mv_aeval_apply (f : ι → rcoords K s) (p : MvPolynomial ι K) (x : s) :
    (MvPolynomial.aeval f p).val x = MvPolynomial.aeval (fun i => (f i).val x) p :=
  MvPolynomial.comp_aeval_apply f (rpoint K x) p
theorem DefinedOver.adjoin_rcoords (hs : DefinedOver K s)
    {u : Set (s → ℂ)} (hu : ∀ f ∈ u, RationalOn K f) (h : Algebra.adjoin ℂ u = coords s) :
    Algebra.adjoin K u = rcoords K s := by
  apply le_antisymm
  · refine Algebra.adjoin_le (fun f hf => ⟨?_, hu _ hf⟩)
    rw [← h]
    exact Algebra.subset_adjoin hf
  · intro f hf
    apply (hs.mem_adjoin_iff hf.2 hu).mp
    rw [h]
    exact hf.1
theorem ZInducing.adjoin_rcoords {g : s → ι → ℂ}
    (hg : ZInducing g) (hr : RationalOn K g) (hs : DefinedOver K s) :
    Algebra.adjoin K (range fun i x => g x i) = rcoords K s :=
  hs.adjoin_rcoords (forall_mem_range.mpr (rationalOn_pi_iff.mp hr))
    (zInducing_pi_complex_iff.mp hg)
theorem ZInducing.adjoin_eq_top_rcoords {f : ι → rcoords K s}
    (hf : ZInducing fun x i => (f i).val x) (hs : DefinedOver K s) :
    Algebra.adjoin K (range f) = ⊤ := by
  apply Subalgebra.map_injective (f := (rcoords K s).val) Subtype.val_injective
  rw [AlgHom.map_adjoin, ← range_comp, Algebra.map_top, Subalgebra.range_val]
  exact hf.adjoin_rcoords (rationalOn_pi_iff.mpr fun _ => rationalOn_rcoord _) hs
theorem ZInducing.surjective_aeval_rcoords {f : ι → rcoords K s}
    (hf : ZInducing fun x i => (f i).val x) (hs : DefinedOver K s) :
    Function.Surjective (MvPolynomial.aeval (R := K) f) := by
  rw [← AlgHom.range_eq_top, MvPolynomial.aeval_range]
  exact hf.adjoin_eq_top_rcoords hs
theorem ZInducing.mem_rcoords_iff {g : s → ι → ℂ}
    (hg : ZInducing g) (hr : RationalOn K g) (hs : DefinedOver K s)
    {f : s → ℂ} :
    f ∈ rcoords K s ↔ ∃ p : MvPolynomial ι K, ∀ x, MvPolynomial.aeval (g x) p = f x := by
  constructor
  · intro hf
    let v i := (hg.regular.apply i).rcoord (rationalOn_pi_iff.mp hr i)
    obtain ⟨p,hp⟩ := hg.surjective_aeval_rcoords (f := v) hs ⟨f,hf⟩
    exact ⟨p, fun x => (rcoord_mv_aeval_apply v p x).symm.trans
      (congrFun (congrArg Subtype.val hp) x)⟩
  · rintro ⟨p,hp⟩
    rw [← funext hp]
    exact (hg.regular.mv_aeval p).mem_rcoords (hr.mv_aeval p)
theorem ZInducing.regular_rationalOn_iff {g : s → ι → ℂ}
    (hg : ZInducing g) (hr : RationalOn K g) (hs : DefinedOver K s)
    {f : s → ℂ} :
    Regular f ∧ RationalOn K f ↔
      ∃ p : MvPolynomial ι K, ∀ x, MvPolynomial.aeval (g x) p = f x :=
  Groups.mem_rcoords_iff.symm.trans (hg.mem_rcoords_iff hr hs)
theorem ZInducing.regular_equivariantOver_iff {g : X → ι → ℂ}
    (hg : ZInducing g) (hr : EquivariantOver K g) {f : X → ℂ} :
    Regular f ∧ EquivariantOver K f ↔
      ∃ p : MvPolynomial ι K, ∀ x, MvPolynomial.aeval (g x) p = f x := by
  constructor
  · rintro ⟨hf,he⟩
    obtain ⟨p,hp⟩ := ((hg.restrict univ).regular_rationalOn_iff
      (hr.restrict _) definedOver_univ).mp ⟨hf.restrict univ, he.restrict _⟩
    exact ⟨p, fun x => hp ⟨x,trivial⟩⟩
  · rintro ⟨p,hp⟩
    rw [← funext hp]
    exact ⟨hg.regular.mv_aeval p, hr.mv_aeval p⟩
variable [RationalFrame X]
theorem Regular.exists_extend_equivariantOver (hs : DefinedOver K s)
    {f : s → ℂ} (hf : Regular f) (hr : RationalOn K f) :
    ∃ g : X → ℂ, Regular g ∧ EquivariantOver K g ∧ ∀ x : s, g x = f x := by
  obtain ⟨ι,p,hp,hpr⟩ := exists_zInducing_rat X
  obtain ⟨q,hq⟩ := ((hp.restrict s).regular_rationalOn_iff
    ((hpr.of_rat K).restrict s) hs).mp ⟨hf,hr⟩
  exact ⟨_, hp.regular.mv_aeval q, (hpr.of_rat K).mv_aeval q, hq⟩
theorem DefinedOver.fg_rcoords [ZFiniteType X] (hs : DefinedOver K s) :
    (rcoords K s).FG := by
  obtain ⟨n,p,hp,hpr⟩ := exists_zInducing_fin_rat (ZFiniteType.fg X)
  exact Subalgebra.fg_def.mpr
    ⟨_, finite_range _, (hp.restrict s).adjoin_rcoords ((hpr.of_rat K).restrict s) hs⟩
theorem DefinedOver.finiteType_rcoords [ZFiniteType X] (hs : DefinedOver K s) :
    Algebra.FiniteType K (rcoords K s) :=
  (Subalgebra.fg_iff_finiteType _).mp hs.fg_rcoords
theorem adjoin_rcoords_eq_coords :
    Algebra.adjoin ℂ (rcoords K s : Set (s → ℂ)) = coords s := by
  refine le_antisymm (Algebra.adjoin_le fun _ hf => hf.1) ?_
  obtain ⟨ι,p,hp,hpr⟩ := exists_zInducing_rat X
  rw [← zInducing_pi_complex_iff.mp (hp.restrict s)]
  exact Algebra.adjoin_mono (range_subset_iff.mpr fun i =>
    ((hp.regular.apply i).restrict s).mem_rcoords
      ((equivariantOver_pi_iff.mp hpr i).of_rat K |>.restrict s))
theorem zInducing_rcoords :
    ZInducing (fun x (f : rcoords K s) => f.val x) :=
  zInducing_of_adjoin (adjoin_rcoords_eq_coords (K := K))
theorem adjoin_range_rcoordsMap :
    Algebra.adjoin ℂ (range (rcoordsMap K s)) = ⊤ :=
  zInducing_coord_iff.mp zInducing_rcoords
theorem span_range_rcoordsMap :
    Submodule.span ℂ (range (rcoordsMap K s)) = ⊤ := by
  rw [← show (⊤ : Subalgebra ℂ (coords s)).toSubmodule = ⊤ from rfl,
    ← adjoin_range_rcoordsMap (K := K), Algebra.adjoin_eq_span]
  exact congrArg (fun u : Submonoid (coords s) => Submodule.span ℂ (u : Set (coords s)))
    (Submonoid.closure_eq (rcoordsMap K s).range.toSubmonoid).symm
theorem span_rcoords :
    Submodule.span ℂ (rcoords K s : Set (s → ℂ)) = (coords s).toSubmodule := by
  rw [← adjoin_rcoords_eq_coords (K := K), Algebra.adjoin_eq_span]
  exact congrArg (fun u : Submonoid (s → ℂ) => Submodule.span ℂ (u : Set (s → ℂ)))
    (Submonoid.closure_eq (rcoords K s).toSubmonoid).symm
theorem surjective_baseChange_rcoordsMap :
    Function.Surjective (AlgHom.liftEquiv K ℂ _ _ (rcoordsMap K s)) := by
  rw [← AlgHom.range_eq_top]
  apply top_unique
  conv_lhs => rw [← adjoin_range_rcoordsMap (K := K)]
  exact Algebra.adjoin_le (range_subset_iff.mpr fun f =>
    ⟨1 ⊗ₜ f, (AlgHom.liftEquiv_tmul ..).trans (one_smul ..)⟩)
omit [RationalFrame X] in
theorem DefinedOver.injective_baseChange_rcoordsMap (hs : DefinedOver K s) :
    Function.Injective (AlgHom.liftEquiv K ℂ _ _ (rcoordsMap K s)) := by
  apply (injective_iff_map_eq_zero _).mpr
  let b := Module.Free.chooseBasis K ℂ
  intro z hz
  obtain ⟨f,rfl⟩ := TensorProduct.eq_repr_basis_left b z
  rw [Finsupp.sum, map_sum] at hz
  simp_rw [AlgHom.liftEquiv_tmul] at hz
  have he (x : s) : ∑ i ∈ f.support, b i * (f i).val x = 0 := by
    simpa [smul_eq_mul] using congrArg (point x) hz
  apply Finset.sum_eq_zero
  intro i hi
  have hv := hs.eq_zero_of_sum b.linearIndependent (fun j => rationalOn_rcoord (f j)) he i hi
  rw [show f i = 0 from Subtype.ext hv]
  exact TensorProduct.tmul_zero _ _
public def DefinedOver.baseChange (hs : DefinedOver K s) :
    ℂ ⊗[K] rcoords K s ≃ₐ[ℂ] coords s :=
  AlgEquiv.ofBijective _
    ⟨hs.injective_baseChange_rcoordsMap, surjective_baseChange_rcoordsMap⟩
@[simp] theorem DefinedOver.baseChange_tmul (hs : DefinedOver K s)
    (z : ℂ) (f : rcoords K s) :
    hs.baseChange (z ⊗ₜ f) = z • rcoordsMap K s f :=
  AlgHom.liftEquiv_tmul (rcoordsMap K s) z f
@[simp] theorem DefinedOver.baseChange_symm_rcoordsMap (hs : DefinedOver K s)
    (f : rcoords K s) :
    hs.baseChange.symm (rcoordsMap K s f) = 1 ⊗ₜ f :=
  hs.baseChange.injective (by simp)
theorem exists_rcoords_sum (b : Module.Basis ι K ℂ) (f : coords s) :
    ∃ (I : Finset ι) (g : ι → rcoords K s),
      ∑ i ∈ I, b i • rcoordsMap K s (g i) = f := by
  obtain ⟨z,rfl⟩ := surjective_baseChange_rcoordsMap (K := K) f
  obtain ⟨g,rfl⟩ := TensorProduct.eq_repr_basis_left b z
  exact ⟨g.support, g, by simp [Finsupp.sum, AlgHom.liftEquiv_tmul]⟩
theorem Regular.exists_rationalOn_sum (b : Module.Basis ι K ℂ)
    {f : s → ℂ} (hf : Regular f) :
    ∃ (I : Finset ι) (g : ι → s → ℂ), (∀ i, Regular (g i)) ∧ (∀ i, RationalOn K (g i)) ∧
      ∀ x, ∑ i ∈ I, b i * g i x = f x := by
  obtain ⟨I,g,hg⟩ := exists_rcoords_sum b hf.coord
  refine ⟨I, fun i => (g i).val, fun _ => regular_rcoord _, fun _ => rationalOn_rcoord _,
    fun x => ?_⟩
  simpa [smul_eq_mul] using congrArg (point x) hg
theorem Regular.exists_equivariantOver_sum (b : Module.Basis ι K ℂ)
    {f : X → ℂ} (hf : Regular f) :
    ∃ (I : Finset ι) (g : ι → X → ℂ), (∀ i, Regular (g i)) ∧
      (∀ i, EquivariantOver K (g i)) ∧ ∀ x, ∑ i ∈ I, b i * g i x = f x := by
  obtain ⟨I,g,hg,hr,h⟩ := (hf.restrict univ).exists_rationalOn_sum b
  have he : Regular (fun x => (⟨x,trivial⟩ : (univ : Set X))) := regular_id.subtype_mk _
  exact ⟨I, _, fun i => (hg i).comp he, fun i σ hσ x => hr i σ hσ x _ _, fun x => h _⟩
variable {x : X}
omit [RationalFrame X] in
theorem Regular.eq_zero_of_mem_zClosureOver {f : X → ℂ} (hf : Regular f)
    (he : EquivariantOver K f) (h : ∀ y ∈ s, f y = 0) (hx : x ∈ zClosureOver K s) :
    f x = 0 :=
  zClosureOver_minimal h hf.zClosed_eq_zero
    ((definedOver_singleton_iff.mpr isRationalPoint_zero).preimage he) hx
theorem ZClosed.exists_equivariantOver (hs : ZClosed s) (hd : DefinedOver K s) (hx : x ∉ s) :
    ∃ f : X → ℂ, Regular f ∧ EquivariantOver K f ∧ (∀ y ∈ s, f y = 0) ∧ f x ≠ 0 := by
  obtain ⟨f,hf,hfx⟩ := hs.exists_coord hx
  let b := Module.Free.chooseBasis K ℂ
  obtain ⟨I,g,hg,hr,h⟩ := (regular_coord f).exists_equivariantOver_sum b
  have hz := hd.eq_zero_of_sum (I := I) b.linearIndependent (fun i => (hr i).restrict s)
    (fun y => (h _).trans (hf _ y.prop))
  obtain ⟨i,hi,hix⟩ : ∃ i ∈ I, g i x ≠ 0 := by
    by_contra! hc
    exact hfx ((h x).symm.trans (Finset.sum_eq_zero fun i hi => by rw [hc i hi, mul_zero]))
  exact ⟨_,hg i,hr i,fun y hy => congrFun (hz i hi) ⟨y,hy⟩,hix⟩
theorem mem_zClosureOver_iff :
    x ∈ zClosureOver K s ↔
      ∀ f : X → ℂ, Regular f → EquivariantOver K f → (∀ y ∈ s, f y = 0) → f x = 0 := by
  refine ⟨fun hx _ hf he h => hf.eq_zero_of_mem_zClosureOver he h hx, fun h => ?_⟩
  by_contra hc
  obtain ⟨f,hf,he,hz,hn⟩ :=
    zClosed_zClosureOver.exists_equivariantOver definedOver_zClosureOver hc
  exact hn (h f hf he fun _ hy => hz _ (subset_zClosureOver hy))
theorem ZInducing.mem_zClosureOver_iff_polynomial {g : X → ι → ℂ}
    (hg : ZInducing g) (hr : EquivariantOver K g) :
    x ∈ zClosureOver K s ↔
      ∀ p : MvPolynomial ι K, (∀ y ∈ s, MvPolynomial.aeval (g y) p = 0) →
        MvPolynomial.aeval (g x) p = 0 := by
  rw [mem_zClosureOver_iff]
  refine ⟨fun h p => h _ (hg.regular.mv_aeval p) (hr.mv_aeval p), fun h f hf he => ?_⟩
  obtain ⟨p,hp⟩ := (hg.regular_equivariantOver_iff hr).mp ⟨hf,he⟩
  rw [← funext hp]
  exact h p
theorem DefinedOver.mem_zClosureOver_iff_rcoords
    (hs : DefinedOver K s) {t : Set s} {y : s} :
    y.val ∈ zClosureOver K (Subtype.val '' t) ↔
      ∀ f : rcoords K s, (∀ z ∈ t, f.val z = 0) → f.val y = 0 := by
  rw [mem_zClosureOver_iff]
  constructor
  · intro h f hf
    obtain ⟨g,hg,he,e⟩ := (regular_rcoord f).exists_extend_equivariantOver hs (rationalOn_rcoord f)
    rw [← e y]
    apply h g hg he
    rintro _ ⟨z,hz,rfl⟩
    rw [e z, hf z hz]
  · intro h f hf he hf0
    exact h ((hf.restrict s).rcoord (he.restrict s)) (fun _ hz => hf0 _ (mem_image_of_mem _ hz))
theorem ZInducing.mem_zClosureOver_iff_polynomial_on {g : s → ι → ℂ}
    (hg : ZInducing g) (hr : RationalOn K g) (hs : DefinedOver K s)
    {t : Set s} {y : s} :
    y.val ∈ zClosureOver K (Subtype.val '' t) ↔
      ∀ p : MvPolynomial ι K, (∀ z ∈ t, MvPolynomial.aeval (g z) p = 0) →
        MvPolynomial.aeval (g y) p = 0 := by
  rw [hs.mem_zClosureOver_iff_rcoords]
  refine ⟨fun h p => h ((hg.regular.mv_aeval p).rcoord (hr.mv_aeval p)), fun h f => ?_⟩
  obtain ⟨p,hp⟩ := (hg.mem_rcoords_iff hr hs).mp f.prop
  rw [← funext hp]
  exact h p
section
variable {A : Type*} [Semiring A] [Algebra K A] [Algebra ℂ A] [IsScalarTower K ℂ A]
public def DefinedOver.lift (hs : DefinedOver K s) (f : rcoords K s →ₐ[K] A) :
    coords s →ₐ[ℂ] A :=
  (AlgHom.liftEquiv K ℂ _ _ f).comp hs.baseChange.symm.toAlgHom
@[simp] theorem DefinedOver.lift_rcoordsMap (hs : DefinedOver K s)
    (f : rcoords K s →ₐ[K] A) (g : rcoords K s) :
    hs.lift f (rcoordsMap K s g) = f g := by
  simp [lift, AlgHom.liftEquiv_tmul]
end
theorem rcoordsMap_algHom_ext {A : Type*} [Semiring A] [Algebra ℂ A]
    {f g : coords s →ₐ[ℂ] A} (h : ∀ i, f (rcoordsMap K s i) = g (rcoordsMap K s i)) :
    f = g := by
  apply AlgHom.ext_of_adjoin_eq_top (adjoin_range_rcoordsMap (K := K))
  rintro _ ⟨i,rfl⟩
  exact h i
theorem rpoint_injective [ZSeparated s] :
    Function.Injective (rpoint K : s → _) :=
  fun _ _ h => (zInducing_rcoords (K := K)).injective (funext (DFunLike.congr_fun h))
theorem DefinedOver.bijective_rpoint [Affine s] (hs : DefinedOver K s) :
    Function.Bijective (rpoint K : s → _) := by
  refine ⟨rpoint_injective, fun f => ?_⟩
  obtain ⟨x,hx⟩ := (Affine.bijective_point _).2 (hs.lift f)
  exact ⟨x, AlgHom.ext fun g =>
    (DFunLike.congr_fun hx (rcoordsMap K s g)).trans (hs.lift_rcoordsMap f g)⟩
theorem exists_extension_complex (R : Type) [CommRing R] [Algebra K R] :
    ∃ (A : Type) (_ : CommRing A) (_ : Algebra K A) (_ : Algebra ℂ A)
      (_ : IsScalarTower K ℂ A) (j : R →ₐ[K] A), Function.Injective j :=
  ⟨ℂ ⊗[K] R, inferInstance, inferInstance, inferInstance, inferInstance,
    Algebra.TensorProduct.includeRight,
    Algebra.TensorProduct.includeRight_injective (algebraMap K ℂ).injective⟩
theorem DefinedOver.comap_map_rcoordsMap (hs : DefinedOver K s) (I : Ideal (rcoords K s)) :
    Ideal.comap (rcoordsMap K s) (I.map (rcoordsMap K s)) = I := by
  obtain ⟨A,_,_,_,_,j,hj⟩ := exists_extension_complex (K := K) (rcoords K s ⧸ I)
  let f := hs.lift (j.comp (Ideal.Quotient.mkₐ K I))
  have hf (g : rcoords K s) : rcoordsMap K s g ∈ RingHom.ker f ↔ g ∈ I := by
    rw [RingHom.mem_ker, hs.lift_rcoordsMap, AlgHom.comp_apply,
      map_eq_zero_iff j hj]
    exact Ideal.Quotient.eq_zero_iff_mem
  have le : I.map (rcoordsMap K s) ≤ RingHom.ker f :=
    Ideal.map_le_iff_le_comap.mpr fun g hg => (hf g).mpr hg
  exact le_antisymm (fun g hg => (hf g).mp (le hg)) Ideal.le_comap_map
theorem DefinedOver.rcoordsMap_mem_map_iff (hs : DefinedOver K s)
    {I : Ideal (rcoords K s)} {f : rcoords K s} :
    rcoordsMap K s f ∈ I.map (rcoordsMap K s) ↔ f ∈ I := by
  rw [← Ideal.mem_comap, hs.comap_map_rcoordsMap]
end OAI.NumberTheory.Transcendence.Groups
end
end

-- Groups.Affine.Topology
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Groups
open Set Topology TopologicalSpace
noncomputable local instance (priority := high) _lhinst_d60f_zariski_1 : (X : Type) → [OAI.NumberTheory.Transcendence.Groups.Preaffine X] → TopologicalSpace.{0} X := @_root_.OAI.NumberTheory.Transcendence.Groups.zariski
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
end OAI.NumberTheory.Transcendence.Groups
end
end

-- Groups.Affine.Units
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Groups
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
noncomputable local instance (priority := high) _lhinst_03e7_zariski_1 : (X : Type) → [OAI.NumberTheory.Transcendence.Groups.Preaffine X] → TopologicalSpace.{0} X := @_root_.OAI.NumberTheory.Transcendence.Groups.zariski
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
end OAI.NumberTheory.Transcendence.Groups
end
end

-- Groups.Group.Basic
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Groups
open Set
noncomputable local instance (priority := high) _lhinst_2b95_zariski_1 : (X : Type) → [OAI.NumberTheory.Transcendence.Groups.Preaffine X] → TopologicalSpace.{0} X := @_root_.OAI.NumberTheory.Transcendence.Groups.zariski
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
end OAI.NumberTheory.Transcendence.Groups
end
end

-- Groups.Affine.Null
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Groups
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
noncomputable local instance (priority := high) _lhinst_e14b_zariski_1 : (X : Type) → [OAI.NumberTheory.Transcendence.Groups.Preaffine X] → TopologicalSpace.{0} X := @_root_.OAI.NumberTheory.Transcendence.Groups.zariski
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
end OAI.NumberTheory.Transcendence.Groups
end
end

-- Groups.Affine.Descent
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Groups
open Set
variable {X : Type} [Preaffine X] {s t u : Set X}
theorem ZIrreducible.of_dense (hs : ZIrreducible s) (h : s ⊆ Groups.zClosure t)
    (h' : t ⊆ Groups.zClosure s) : ZIrreducible t := by
  rw [← zIrreducible_zClosure_iff, ← Set.Subset.antisymm
    (zClosure_minimal h zClosed_zClosure) (zClosure_minimal h' zClosed_zClosure)]
  exact hs.zClosure
theorem ZIrreducible.of_subset_zClosure (hs : ZIrreducible s)
    (h : s ⊆ t) (h' : t ⊆ Groups.zClosure s) : ZIrreducible t :=
  hs.of_dense (h.trans subset_zClosure) h'
theorem ZIrreducible.inter_zClosure (hs : ZIrreducible s) (h : s ⊆ t) :
    ZIrreducible (t ∩ Groups.zClosure s) :=
  hs.of_subset_zClosure (subset_inter h subset_zClosure) inter_subset_right
theorem ZIsComponent.inter_zClosure_eq (hs : ZIsComponent s t) :
    t ∩ zClosure s = s :=
  (hs.eq (hs.irreducible.inter_zClosure hs.subset) inter_subset_left
    (subset_inter hs.subset subset_zClosure)).symm
section
namespace ZIsComponent
variable [ZFiniteType X]
theorem zClosure_dense_inter (hu : ZIsComponent u t) (h : s ⊆ t) (hd : t ⊆ zClosure s) :
    zClosure (s ∩ u) = zClosure u := by
  apply Set.Subset.antisymm (zClosure_mono inter_subset_right)
  obtain ⟨v,hv,hne,hsub⟩ := hu.exists_open
  rw [← hu.irreducible.zClosure_inter hv (hne.mono (subset_inter hsub inter_subset_right))]
  apply zClosure_minimal _ zClosed_zClosure
  calc u ∩ v
    _ ⊆ v ∩ zClosure s := subset_inter inter_subset_right
      (inter_subset_left.trans (hu.subset.trans hd))
    _ ⊆ zClosure (v ∩ s) := hv.inter_zClosure
    _ ⊆ zClosure (s ∩ u) :=
      zClosure_mono fun _ ⟨hx,hy⟩ => ⟨hy, hsub ⟨h hy,hx⟩⟩
theorem dense_inter (hu : ZIsComponent u t) (h : s ⊆ t) (hd : t ⊆ zClosure s) :
    ZIsComponent (s ∩ u) s := by
  have e := hu.zClosure_dense_inter h hd
  refine ⟨?_, inter_subset_left, fun v hv hvs huv => subset_inter hvs ?_⟩
  · rw [← zIrreducible_zClosure_iff, e]
    exact hu.irreducible.zClosure
  · refine (subset_inter (hvs.trans h) subset_zClosure).trans <|
      hu.maximal (hv.inter_zClosure (hvs.trans h)) inter_subset_left
        (subset_inter hu.subset ?_)
    exact subset_zClosure.trans (e ▸ zClosure_mono huv)
theorem extend (hu : ZIsComponent u s) (h : s ⊆ t) (hd : t ⊆ zClosure s) :
    ZIsComponent (t ∩ zClosure u) t := by
  obtain ⟨v,hv,huv⟩ := hu.irreducible.exists_component (hu.subset.trans h)
  rw [hu.eq (hv.dense_inter h hd).irreducible inter_subset_left (subset_inter hu.subset huv),
    hv.zClosure_dense_inter h hd, hv.inter_zClosure_eq]
  exact hv
theorem zClosure_component (hu : ZIsComponent u s) : ZIsComponent (zClosure u) (zClosure s) := by
  have := hu.extend subset_zClosure (Subset.rfl (s := Groups.zClosure s))
  rwa [inter_eq_self_of_subset_right (zClosure_mono hu.subset)] at this
end ZIsComponent
end
variable [HasSigma X] [RationalFrame X]
variable {K : Type} [Field K] [Algebra K ℂ]
omit [RationalFrame X] in
public instance : IsReduced (rcoords K s) :=
  isReduced_of_injective (rcoordsMap K s) rcoordsMap_injective
theorem DefinedOver.isRationalPoint_iff_rcoords [ZSeparated s]
    (hs : DefinedOver K s) {x : s} :
    IsRationalPoint K x.val ↔
      ∀ f : rcoords K s, f.val x ∈ Set.range (algebraMap K ℂ) := by
  simp only [← isRationalPoint_iff]
  refine ⟨fun h f => (rationalOn_rcoord f).isRationalPoint h, fun h σ hσ => ?_⟩
  let y : s := ⟨_, hs σ hσ x.prop⟩
  have e : y = x := (zInducing_rcoords (K := K)).injective <| funext fun f =>
    ((rationalOn_rcoord f).twist_eq hσ (x := x) (x' := y) rfl).symm.trans (h f σ hσ)
  exact congrArg Subtype.val e
theorem DefinedOver.exists_isRationalPoint_algHom [Affine s]
    (hs : DefinedOver K s) (φ : rcoords K s →ₐ[K] K) :
    ∃ x : s, IsRationalPoint K x.val ∧ ∀ f : rcoords K s, f.val x = algebraMap K ℂ (φ f) := by
  obtain ⟨x,hx⟩ := hs.bijective_rpoint.2 ((Algebra.ofId K ℂ).comp φ)
  exact ⟨x, hs.isRationalPoint_iff_rcoords.mpr fun f => ⟨φ f, (DFunLike.congr_fun hx f).symm⟩,
    DFunLike.congr_fun hx⟩
section
variable [Affine X] [IsAlgClosed K]
theorem ZClosed.zClosure_isRationalPoint (hs : ZClosed s) (hd : DefinedOver K s) :
    zClosure {x | x ∈ s ∧ IsRationalPoint K x} = s := by
  set t := {x | x ∈ s ∧ IsRationalPoint K x}
  have ht : DefinedOver K t := .of_isRationalPoint fun _ h => h.2
  apply Set.Subset.antisymm (zClosure_minimal (fun _ h => h.1) hs)
  rw [← ht.zClosureOver_eq]
  have := hs.affine
  have := hd.finiteType_rcoords
  refine fun x hx => mem_zClosureOver_iff.mpr fun f hf he hz => ?_
  let g := (hf.restrict s).rcoord (he.restrict s)
  have hg : g = 0 := by
    apply eq_zero_of_forall_algHom K K
    intro φ
    obtain ⟨y,hy,e⟩ := hd.exists_isRationalPoint_algHom φ
    apply (algebraMap K ℂ).injective
    rw [← e, map_zero]
    exact hz _ ⟨y.prop,hy⟩
  exact congrFun (congrArg Subtype.val hg) ⟨x,hx⟩
theorem zClosure_isRationalPoint :
    zClosure {x : X | IsRationalPoint K x} = univ := by
  simpa using (zClosed_univ (X := X)).zClosure_isRationalPoint (definedOver_univ (K := K))
theorem ZConstructible.zClosure_isRationalPoint_of_closure (hs : ZConstructible s)
    (hd : DefinedOver K (zClosure s)) :
    zClosure {x | x ∈ s ∧ IsRationalPoint K x} = zClosure s := by
  apply Set.Subset.antisymm (zClosure_mono fun _ h => h.1)
  obtain ⟨u,hu,hsub,hde⟩ := hs.exists_relative_dense_open subset_zClosure (Subset.refl _)
  refine hde.trans (zClosure_minimal ?_ zClosed_zClosure)
  rw [inter_comm, ← zClosed_zClosure.zClosure_isRationalPoint hd]
  exact hu.inter_zClosure.trans (zClosure_mono fun _ h => ⟨hsub ⟨h.2.1,h.1⟩,h.2.2⟩)
theorem ZConstructible.zClosure_isRationalPoint (hs : ZConstructible s)
    (hd : DefinedOver K s) :
    zClosure {x | x ∈ s ∧ IsRationalPoint K x} = zClosure s :=
  hs.zClosure_isRationalPoint_of_closure hd.zClosure
theorem ZConstructible.exists_isRationalPoint (hs : ZConstructible s)
    (hd : DefinedOver K s) (hn : s.Nonempty) :
    ∃ x ∈ s, IsRationalPoint K x := by
  change Set.Nonempty {x | x ∈ s ∧ IsRationalPoint K x}
  rwa [← zClosure_nonempty, hs.zClosure_isRationalPoint hd, zClosure_nonempty]
theorem ZClosed.exists_isRationalPoint (hs : ZClosed s)
    (hd : DefinedOver K s) (hn : s.Nonempty) :
    ∃ x ∈ s, IsRationalPoint K x :=
  hs.zConstructible.exists_isRationalPoint hd hn
theorem ZIsComponent.definedOver (ht : ZIsComponent t s)
    (hs : DefinedOver K s) :
    DefinedOver K t := by
  let q := {x | x ∈ zClosure s ∧ IsRationalPoint K x}
  have hq : zClosure q = zClosure s := zClosed_zClosure.zClosure_isRationalPoint hs.zClosure
  have ht' := ht.zClosure_component
  have e := ht'.zClosure_dense_inter (fun x (hx : x ∈ q) => hx.1) hq.ge
  rw [zClosure_zClosure] at e
  rw [← ht.inter_zClosure_eq, ← e]
  exact hs.inter (DefinedOver.of_isRationalPoint fun _ h => h.1.2).zClosure
theorem ZIrreducible.zClosureOver_irreducible (hs : ZIrreducible s) :
    ZIrreducible (zClosureOver K s) := by
  obtain ⟨t,ht,hst⟩ := hs.exists_component (subset_zClosureOver (K := K))
  have h := zClosureOver_minimal hst (ht.zClosed zClosed_zClosureOver)
    (ht.definedOver definedOver_zClosureOver)
  rw [h.antisymm ht.subset]
  exact ht.irreducible
theorem zIrreducible_zClosureOver_singleton (x : X) :
    ZIrreducible (zClosureOver K {x}) :=
  zIrreducible_singleton.zClosureOver_irreducible
end
section
variable [ZFiniteType X]
theorem ZInducing.finite_equations_zClosureOver {ι : Type} {g : X → ι → ℂ}
    (hg : ZInducing g) (hr : EquivariantOver K g) (s : Set X) :
    ∃ p : Finset (MvPolynomial ι K),
      zClosureOver K s = {x | ∀ f ∈ p, MvPolynomial.aeval (g x) f = 0} := by
  classical
  let u := {f : MvPolynomial ι K | ∀ y ∈ s, MvPolynomial.aeval (g y) f = 0}
  let S (f : MvPolynomial ι K) := {x | MvPolynomial.aeval (g x) f = 0}
  obtain ⟨t, ht⟩ := exists_finite_iInter_zClosed (f := fun f : u => S f.val)
    (fun _ => (hg.regular.mv_aeval _).zClosed_eq_zero)
  refine ⟨t.image Subtype.val, ?_⟩
  calc
    _ = ⋂ f : u, S f.val := by
      ext x
      rw [hg.mem_zClosureOver_iff_polynomial hr, mem_iInter, Subtype.forall]
      rfl
    _ = _ := by
      rw [← ht]
      ext
      simp [S]
theorem ZClosed.exists_finite_params (hs : ZClosed s) (hd : DefinedOver K s) :
    ∃ a : Finset K, ∀ σ : GalC, (∀ k ∈ a, σ (algebraMap K ℂ k) = algebraMap K ℂ k) →
      MapsTo (twist σ) s s := by
  classical
  obtain ⟨ι,g,hg,hr⟩ := exists_zInducing_rat X
  obtain ⟨p,hp⟩ := hg.finite_equations_zClosureOver (hr.of_rat K) s
  rw [hs.zClosureOver_eq hd] at hp
  have H (f : MvPolynomial ι K) :
      ∃ a : Finset K, ∀ σ : GalC, (∀ k ∈ a, σ (algebraMap K ℂ k) = algebraMap K ℂ k) →
        ∀ x : X,
          σ (MvPolynomial.aeval (g x) f) = MvPolynomial.aeval (g (twist σ x)) f := by
    induction f using MvPolynomial.induction_on with
    | C k =>
      exact ⟨{k}, fun _ h _ => by simpa using h k (by simp)⟩
    | add _ _ ha hb =>
      obtain ⟨a,ha⟩ := ha
      obtain ⟨b,hb⟩ := hb
      refine ⟨a ∪ b, fun σ h x => ?_⟩
      rw [map_add, map_add, map_add,
        ha σ (fun _ hk => h _ (Finset.mem_union_left _ hk)),
        hb σ (fun _ hk => h _ (Finset.mem_union_right _ hk))]
    | mul_X _ i ha =>
      obtain ⟨a,ha⟩ := ha
      refine ⟨a, fun σ h x => ?_⟩
      rw [map_mul, map_mul, map_mul, ha σ h, MvPolynomial.aeval_X,
        MvPolynomial.aeval_X, ← hr σ (.rat _)]
      rfl
  choose a ha using H
  rw [hp]
  refine ⟨p.biUnion a, fun σ h x hx f hf => ?_⟩
  rw [← ha f σ (fun _ hk => h _ (Finset.mem_biUnion.mpr ⟨f,hf,hk⟩)), hx f hf, map_zero]
end
variable {L : Type} [Field L] [Algebra L ℂ]
public def zConjugates (K : Type) [Field K] [Algebra K ℂ] (s : Set X) : Set (Set X) :=
  {t | ∃ σ : GalC, Fixes σ K ∧ twist σ '' s = t}
omit [RationalFrame X] in
theorem zClosureOver_eq_zClosure_sUnion (s : Set X) :
    zClosureOver K s = zClosure (⋃₀ zConjugates K s) := by
  unfold zClosureOver
  congr 1
  ext
  simp [zConjugates]
theorem ZClosed.zClosureOver_eq_sUnion (hs : ZClosed s) (hf : (zConjugates K s).Finite) :
    zClosureOver K s = ⋃₀ zConjugates K s := by
  have := hf.to_subtype
  rw [zClosureOver_eq_zClosure_sUnion, sUnion_eq_iUnion]
  apply ZClosed.zClosure_eq
  apply zClosed_iUnion
  rintro ⟨_,σ,-,rfl⟩
  exact hs.image_twist σ
section Finite
omit [Preaffine X] [RationalFrame X]
theorem DefinedOver.image_twist_eq_of_agree (hs : DefinedOver L s)
    {σ τ : GalC} (h : ∀ x : L, σ (algebraMap L ℂ x) = τ (algebraMap L ℂ x)) :
    twist σ '' s = twist τ '' s := by
  have hfix : Fixes (σ.trans τ.symm) L := fun x => by
    rw [RingEquiv.trans_apply, h, τ.symm_apply_apply]
  conv_rhs => rw [← hs.image_twist hfix, image_image]
  simp only [twist_trans, twist_twist_symm]
variable (K) [Algebra K L] [IsScalarTower K L ℂ]
theorem DefinedOver.finite_zConjugates [FiniteDimensional K L] (hs : DefinedOver L s) :
    (zConjugates K s).Finite := by
  choose σ hσ e using fun t : zConjugates K s => t.prop
  apply Set.finite_coe_iff.mp
  refine Finite.of_injective
    (fun t => (hσ t).algEquiv.toAlgHom.comp (IsScalarTower.toAlgHom K L ℂ)) ?_
  intro t u h
  apply Subtype.ext
  rw [← e t, ← e u]
  exact hs.image_twist_eq_of_agree (DFunLike.congr_fun h)
end Finite
section
variable [ZFiniteType X]
variable (K) [Algebra K L] [Algebra.IsAlgebraic K L]
omit [Algebra K ℂ] in
theorem ZClosed.definedOver_finite (hs : ZClosed s) (hd : DefinedOver L s) :
    ∃ E : IntermediateField K L, FiniteDimensional K E ∧ DefinedOver E s := by
  obtain ⟨a,ha⟩ := hs.exists_finite_params hd
  let E := IntermediateField.adjoin K (a : Set L)
  exact ⟨E, IntermediateField.finiteDimensional_adjoin fun _ _ =>
      (Algebra.IsAlgebraic.isAlgebraic _).isIntegral,
    fun σ h => ha σ (fun k hk =>
      h ⟨k, IntermediateField.subset_adjoin K (a : Set L) hk⟩)⟩
variable (L)
omit [Algebra K ℂ] in
theorem exists_zClosureOver_finite (s : Set X) :
    ∃ E : IntermediateField K L,
      FiniteDimensional K E ∧ zClosureOver E s = zClosureOver L s := by
  obtain ⟨E,hE,hd⟩ := (zClosed_zClosureOver (K := L) (s := s)).definedOver_finite K
    definedOver_zClosureOver
  exact ⟨E,hE,(zClosureOver_minimal subset_zClosureOver zClosed_zClosureOver hd).antisymm
    zClosureOver_anti⟩
variable [IsScalarTower K L ℂ]
theorem ZClosed.finite_zConjugates (hs : ZClosed s) (hd : DefinedOver L s) :
    (zConjugates K s).Finite := by
  obtain ⟨E,hE,he⟩ := hs.definedOver_finite K hd
  exact he.finite_zConjugates K
theorem finite_zConjugates_zClosureOver (s : Set X) :
    (zConjugates K (zClosureOver L s)).Finite :=
  zClosed_zClosureOver.finite_zConjugates K L definedOver_zClosureOver
theorem zClosureOver_eq_sUnion (s : Set X) :
    zClosureOver K s = ⋃₀ zConjugates K (zClosureOver L s) := by
  rw [← zClosed_zClosureOver.zClosureOver_eq_sUnion (finite_zConjugates_zClosureOver K L s)]
  exact (zClosureOver_mono subset_zClosureOver).antisymm
    (zClosureOver_minimal zClosureOver_anti zClosed_zClosureOver definedOver_zClosureOver)
end
section
variable [Affine X]
variable (K L) [Algebra K L] [IsScalarTower K L ℂ] [Algebra.IsAlgebraic K L] [IsAlgClosed L]
theorem ZIrreducible.component_mem_zConjugates (hs : ZIrreducible s)
    (ht : ZIsComponent t (zClosureOver K s)) :
    t ∈ zConjugates K (zClosureOver L s) := by
  have sub := ht.subset
  rw [zClosureOver_eq_sUnion K L] at sub
  have hclosed : ∀ u ∈ zConjugates K (zClosureOver L s), ZClosed u := by
    rintro _ ⟨σ,-,rfl⟩
    exact zClosed_zClosureOver.image_twist _
  obtain ⟨_,⟨σ,hσ,rfl⟩,hu⟩ := ht.irreducible.subset_sUnion
    (finite_zConjugates_zClosureOver K L s) hclosed sub
  exact ⟨σ,hσ,(ht.eq (hs.zClosureOver_irreducible.image_twist _)
    (image_subset_iff.mpr fun _ hx => definedOver_zClosureOver σ hσ
      (zClosureOver_anti hx)) hu).symm⟩
theorem ZIrreducible.isComponent_zClosureOver (hs : ZIrreducible s) :
    ZIsComponent (zClosureOver L s) (zClosureOver K s) := by
  obtain ⟨t,ht,-⟩ := hs.exists_component (subset_zClosureOver (K := K))
  obtain ⟨σ,hσ,rfl⟩ := hs.component_mem_zConjugates K L ht
  have h := ht.image_twist σ.symm
  rwa [definedOver_zClosureOver.image_twist hσ.symm, image_image,
    show (fun x : X => twist σ.symm (twist σ x)) = id from
      funext (twist_symm_twist σ), image_id] at h
theorem ZIrreducible.zComponents_zClosureOver (hs : ZIrreducible s) :
    zComponents (zClosureOver K s) = zConjugates K (zClosureOver L s) := by
  refine Set.ext fun t => ⟨hs.component_mem_zConjugates K L, ?_⟩
  rintro ⟨σ,hσ,rfl⟩
  have h := (hs.isComponent_zClosureOver K L).image_twist σ
  rw [definedOver_zClosureOver.image_twist hσ] at h
  exact h
theorem ZIrreducible.component_eq_zClosureOver (hs : ZIrreducible s)
    (ht : ZIsComponent t (zClosureOver K s)) (h : s ⊆ t) :
    t = zClosureOver L s :=
  ((hs.isComponent_zClosureOver K L).eq ht.irreducible ht.subset
    (zClosureOver_minimal h (ht.zClosed zClosed_zClosureOver)
      (ht.definedOver (definedOver_zClosureOver.mono L)))).symm
end
open Matrix
omit [RationalFrame X] [HasSigma X] in
theorem PrincipalChart.zClosure_preimage {Y : Type} [Preaffine Y]
    {f : X → Y} {d : Y → ℂ} (h : PrincipalChart f d) (v : Set Y) :
    zClosure (f ⁻¹' v) = f ⁻¹' zClosure v :=
  letI := zariski X
  letI := zariski Y
  (h.isOpenEmbedding.isOpenMap.preimage_closure_eq_closure_preimage h.regular.continuous v).symm
variable {ι m n : Type}
theorem zClosure_pi_grid {u : ι → Set ℂ} (hu : ∀ i, (u i).Infinite) :
    zClosure {x : ι → ℂ | ∀ i, x i ∈ u i} = univ := by
  refine eq_univ_of_forall fun x => zInducing_id.mem_zClosure_iff_polynomial.mpr fun p hp => ?_
  have h : p = 0 := by
    apply MvPolynomial.funext_set u hu
    intro y hy
    rw [map_zero]
    exact hp y (fun i => hy i (mem_univ i))
  rw [h, map_zero]
theorem zClosure_matrix_grid {u : m → n → Set ℂ} (hu : ∀ i j, (u i j).Infinite) :
    zClosure {x : Matrix m n ℂ | ∀ i j, x i j ∈ u i j} = univ := by
  let f (x : m × n → ℂ) := Matrix.of fun i j => x (i,j)
  have hf : Regular f := regular_matrix_iff.mpr fun i j => regular_apply (i,j)
  have hm : MapsTo f {x | ∀ ij, x ij ∈ u ij.1 ij.2} {x | ∀ i j, x i j ∈ u i j} :=
    fun _ hx i j => hx (i,j)
  have h := hf.mapsTo_zClosure hm
  rw [zClosure_pi_grid (fun ij : m × n => hu ij.1 ij.2)] at h
  exact eq_univ_of_forall fun x => h (mem_univ (fun ij : m × n => x ij.1 ij.2))
variable (K)
theorem infinite_isRationalPoint :
    Set.Infinite {x : ℂ | IsRationalPoint K x} := by
  have : CharZero K := CharZero.of_module ℂ
  simp only [isRationalPoint_iff, ofPred_mem_eq]
  exact infinite_range_of_injective (algebraMap K ℂ).injective
theorem zClosure_complex_isRationalPoint :
    zClosure {x : ℂ | IsRationalPoint K x} = univ :=
  zClosure_eq_univ_of_infinite (infinite_isRationalPoint K)
theorem zClosure_units_isRationalPoint :
    zClosure {x : ℂˣ | IsRationalPoint K x} = univ := by
  simp only [isRationalPoint_units_iff]
  change zClosure (Units.val ⁻¹' {x : ℂ | IsRationalPoint K x}) = _
  rw [principalChart_units.zClosure_preimage, zClosure_complex_isRationalPoint, preimage_univ]
theorem zClosure_pi_isRationalPoint :
    zClosure {x : ι → ℂ | IsRationalPoint K x} = univ := by
  simp only [isRationalPoint_pi_iff]
  exact zClosure_pi_grid (fun _ => infinite_isRationalPoint K)
theorem zClosure_matrix_isRationalPoint :
    zClosure {x : Matrix m n ℂ | IsRationalPoint K x} = univ := by
  simp only [isRationalPoint_matrix_iff]
  exact zClosure_matrix_grid (fun _ _ => infinite_isRationalPoint K)
variable [Fintype n] [DecidableEq n]
theorem zClosure_GL_isRationalPoint :
    zClosure {x : GL n ℂ | IsRationalPoint K x} = univ := by
  simp only [isRationalPoint_gl_iff]
  change zClosure (Units.val ⁻¹' {x : Matrix n n ℂ | IsRationalPoint K x}) = _
  rw [principalChart_GL.zClosure_preimage, zClosure_matrix_isRationalPoint, preimage_univ]
theorem zClosure_range_GL_map :
    zClosure (range (GeneralLinearGroup.map (algebraMap K ℂ) : GL n K → GL n ℂ)) = univ := by
  simpa only [isRationalPoint_gl_iff_range, ← mem_range, ofPred_mem_eq] using
    zClosure_GL_isRationalPoint K (n := n)
end OAI.NumberTheory.Transcendence.Groups
end
end

-- Groups.Motion.Power
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Groups
open Set
section
variable {A : Type*} [CommRing A]
private theorem injective_of_scalar [IsDomain A] [IsNoetherianRing A] (I : Ideal A)
    (φ : A →+* A) (hI : I ≠ ⊤) (hφ : ∀ x, φ x - x ∈ I)
    (r : A) (hr : IsUnit r) (h : ∀ x ∈ I, φ x - r * x ∈ I ^ 2) :
    Function.Injective φ := by
  have graded (d : ℕ) : ∀ x ∈ I ^ d, φ x - r ^ d * x ∈ I ^ (d + 1) := by
    induction d with
    | zero => simpa using hφ
    | succ d ih =>
      intro x hx
      rw [pow_succ] at hx
      induction hx using Submodule.mul_induction_on' with
      | mem_mul_mem x hx y hy =>
        have hy' : φ y ∈ I := by simpa using I.add_mem (hφ y) hy
        rw [map_mul, pow_succ r,
          show φ x * φ y - r ^ d * r * (x * y) =
            (φ x - r ^ d * x) * φ y + (r ^ d * x) * (φ y - r * y) by ring]
        apply add_mem
        · rw [pow_succ]
          exact Ideal.mul_mem_mul (ih x hx) hy'
        · rw [show d + 1 + 1 = d + 2 from rfl, pow_add]
          exact Ideal.mul_mem_mul (Ideal.mul_mem_left _ _ hx) (h y hy)
      | add x _ y _ hx hy =>
        rw [map_add, mul_add, add_sub_add_comm]
        exact add_mem hx hy
  refine (injective_iff_map_eq_zero φ).mpr fun x hx => ?_
  rw [← Ideal.mem_bot, ← I.iInf_pow_eq_bot_of_isDomain hI, Ideal.mem_iInf]
  intro d
  induction d with
  | zero => simp
  | succ d ih =>
    apply (Submodule.smul_mem_iff_of_isUnit _ (hr.pow d)).mp
    simpa [hx] using graded d x ih
end
variable {X Y : Type} [Preaffine X] [Preaffine Y]
theorem coords_prod_induction {P : coords (X × Y) → Prop}
    (mul : ∀ a : coords X, ∀ b : coords Y, P (regular_fst.pull a * regular_snd.pull b))
    (add : ∀ f g, P f → P g → P (f + g)) (f : coords (X × Y)) : P f := by
  have h : f ∈ regular_fst.pull.range.toSubmodule * regular_snd.pull.range.toSubmodule := by
    rw [Subalgebra.mul_toSubmodule, sup_range_pull_prod]
    trivial
  apply Submodule.mul_induction_on (C := P) h _ add
  rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
  exact mul a b
private theorem cross_mem_sq {Z : Type} [Preaffine Z] {a a' : Z → X} {b b' : Z → Y}
    (ha : Regular a) (ha' : Regular a') (hb : Regular b) (hb' : Regular b')
    {z : Z} (he : a z = a' z) (hd : b z = b' z)
    (f : coords (X × Y)) :
    (ha.prodMk hb).pull f - (ha.prodMk hb').pull f -
    ((ha'.prodMk hb).pull f - (ha'.prodMk hb').pull f) ∈ RingHom.ker (point z) ^ 2 := by
  induction f using coords_prod_induction with
  | mul u v =>
    have hu : ha.pull u - ha'.pull u ∈ RingHom.ker (point z) :=
      sub_eq_zero.mpr (congrArg u.val he)
    have hv : hb.pull v - hb'.pull v ∈ RingHom.ker (point z) :=
      sub_eq_zero.mpr (congrArg v.val hd)
    have h := Ideal.mul_mem_mul hu hv
    rw [sub_mul, mul_sub, mul_sub] at h
    rw [sq]
    exact h
  | add f g hf hg =>
    simp only [map_add, add_sub_add_comm]
    exact add_mem hf hg
section
variable [Group X] [RegularMul X]
private theorem pow_sub_mem_sq (n : ℕ) (f : coords X) (hf : f.val 1 = 0) :
    (regular_id'.pow n).pull f - n * f ∈ RingHom.ker (point (1 : X)) ^ 2 := by
  induction n with
  | zero =>
    rw [Nat.cast_zero, zero_mul, sub_zero,
      show (regular_id'.pow 0).pull f = 0 from Subtype.ext (funext fun x =>
        show f.val (x ^ 0) = 0 by simp [hf])]
    exact zero_mem _
  | succ n ih =>
    have hr : Regular (fun _ : X => (1 : X)) := regular_const
    have h : (regular_id'.pow (n + 1)).pull f - (regular_id'.pow n).pull f - f ∈
        RingHom.ker (point (1 : X)) ^ 2 := by
      convert! cross_mem_sq (regular_id'.pow n) hr regular_id' hr (one_pow n) rfl
        (regular_mul.pull f) using 1
      apply Subtype.ext
      funext x
      change f.val (x ^ (n + 1)) - f.val (x ^ n) - f.val x =
        f.val (x ^ n * x) - f.val (x ^ n * 1) - (f.val (1 * x) - f.val (1 * 1))
      simp [hf, pow_succ]
    rw [Nat.cast_succ, add_mul, one_mul]
    convert! add_mem h ih using 1
    ring
variable [RegularInv X] [ZFiniteType X]
theorem ZConnected.zClosure_range_pow (h : ZConnected (univ : Set X))
    {n : ℕ} (hn : n ≠ 0) : Groups.zClosure (range fun x : X => x ^ n) = univ := by
  have := zIrreducible_univ_iff_isDomain.mp h.zIrreducible_univ
  refine (regular_id'.pow n).injective_pull_iff.mp (injective_of_scalar
    (RingHom.ker (point (1 : X))) (regular_id'.pow n).pull.toRingHom
    (RingHom.ker_ne_top _) ?_ n ?_ (pow_sub_mem_sq n))
  · intro f
    exact sub_eq_zero.mpr (congrArg f.val (one_pow n))
  · rw [← map_natCast (algebraMap ℂ (coords X))]
    exact (isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr hn)).map _
theorem ZConnected.subset_zClosure_image_pow {G : Subgroup X}
    (h : ZConnected (G : Set X)) {n : ℕ} (hn : n ≠ 0) :
    (G : Set X) ⊆ Groups.zClosure ((· ^ n) '' (G : Set X)) := by
  intro x hx
  refine regular_subtype_val.mapsTo_zClosure
    (show MapsTo Subtype.val (range fun x : G => x ^ n) _ from ?_) (x := ⟨x, hx⟩)
    (by rw [h.univ_subgroup.zClosure_range_pow hn]; trivial)
  rintro _ ⟨y, rfl⟩
  exact ⟨y, y.prop, rfl⟩
theorem ZConnected.zClosure_image_pow {G : Subgroup X}
    (h : ZConnected (G : Set X)) {n : ℕ} (hn : n ≠ 0) :
    Groups.zClosure ((· ^ n) '' (G : Set X)) = Groups.zClosure (G : Set X) :=
  Subset.antisymm
    (zClosure_mono (image_subset_iff.mpr fun _ hx => G.pow_mem hx n))
    (zClosure_minimal (h.subset_zClosure_image_pow hn) zClosed_zClosure)
theorem ZConnected.exists_pow_mem {G : Subgroup X}
    (h : ZConnected (G : Set X)) {n : ℕ} (hn : n ≠ 0)
    {U : Set X} (ho : ZOpen U) (hu : ∃ x ∈ G, x ∈ U) :
    ∃ x ∈ G, x ^ n ∈ U := by
  obtain ⟨x, hx, hx'⟩ := hu
  obtain ⟨_, hy, y, hy', rfl⟩ := zClosure_nonempty.mp
    ⟨x, ho.inter_zClosure ⟨hx', h.subset_zClosure_image_pow hn hx⟩⟩
  exact ⟨y, hy', hy⟩
end
section
variable [Group X] [RegularMul X] [RegularInv X] [Affine X] {G H : Subgroup X}
open scoped Pointwise in
theorem ZConnected.exists_pow_mul_pow (h : ZConnected (G : Set X)) (hc : ZClosed (G : Set X))
    {n : ℕ} (hn : n ≠ 0) {x : X} (hx : x ∈ G) :
    ∃ a ∈ G, ∃ b ∈ G, a ^ n * b ^ n = x := by
  have he := (hc.zConstructible.image (regular_id'.pow n)).mul_self_eq_subgroup
    (image_subset_iff.mpr (fun _ hy => G.pow_mem hy n)) (h.subset_zClosure_image_pow hn)
  obtain ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, hab⟩ := he.symm.subset hx
  exact ⟨a, ha, b, hb, hab⟩
theorem ZClosed.zIdentityComponent_le_of_relIndex
    (hc : ZClosed (G : Set X)) (hf : H.relIndex G ≠ 0) :
    Groups.zIdentityComponent G ≤ H := by
  intro x hx
  let n := (H.relIndex G).factorial
  obtain ⟨a, ha, b, hb, rfl⟩ := (zConnected_zIdentityComponent G).exists_pow_mul_pow
    hc.zIdentityComponent (show n ≠ 0 from Nat.factorial_ne_zero _) hx
  have hp : ∀ c ∈ Groups.zIdentityComponent G, c ^ n ∈ H := fun c hc =>
    (Subgroup.pow_mem_of_relIndex_ne_zero_of_dvd hf (Groups.zIdentityComponent_le G hc)
      (fun _ => Nat.dvd_factorial)).1
  exact H.mul_mem (hp a ha) (hp b hb)
theorem ZClosed.relIndex_iff_component
    (hc : ZClosed (G : Set X)) :
    H.relIndex G ≠ 0 ↔ Groups.zIdentityComponent G ≤ H :=
  ⟨hc.zIdentityComponent_le_of_relIndex, fun h =>
    Subgroup.finiteIndex_iff.mp (zOpen_subgroupOf_iff.mpr h).finiteIndex⟩
theorem zOpen_iff_finiteIndex :
    ZOpen (G : Set X) ↔ G.FiniteIndex := by
  refine ⟨ZOpen.finiteIndex, fun h => ?_⟩
  exact zOpen_zIdentityComponent_top.subgroup_mono (zClosed_subgroup_top.zIdentityComponent_le_of_relIndex
    (by simpa using (Subgroup.finiteIndex_iff.mp h)))
end
open Matrix MvPolynomial Filter
variable {n : Type} [DecidableEq n] [Fintype n]
    {G : Subgroup (GL n ℂ)} {S : Set Nat.Primes}
    {A : Type} {ρ : ↥S × A → GL n ℂ}
theorem regular_glValues : Regular (glValues (n := n) (R := ℂ)) := by
  unfold glValues
  exact regular_pi fun ij => (regular_apply ij.2).comp ((regular_apply ij.1).comp (regular_units_val (Y := Matrix n n ℂ)))
theorem ZConnected.exists_aeval_pow_ne_zero (hc : ZConnected (G : Set (GL n ℂ)))
    {d : ℕ} (hd : d ≠ 0) (f : MvPolynomial (n × n) ℤ)
    (h : ∃ x ∈ G, aeval (glValues x) f ≠ 0) :
    ∃ x ∈ G, aeval (glValues (x ^ d)) f ≠ 0 := by
  have hr : Regular (fun x : GL n ℂ => aeval (glValues x) f) := regular_glValues.mv_aeval f
  exact hc.exists_pow_mem hd hr.zOpen_ne_zero h
theorem ResidualBoundedIndex.motion (h : ResidualBoundedIndex G S ρ)
    (hc : ZConnected (G : Set (GL n ℂ))) : Motion G S ρ :=
  h.motion_of_dominant (fun _ => hc.exists_aeval_pow_ne_zero)
theorem Motion.pow (h : Motion G S ρ) (hc : ZConnected (G : Set (GL n ℂ)))
    {d : ℕ} (hd : d ≠ 0) :
    Motion G S (fun t => ρ t ^ d) :=
  h.pow_of_dominant d (hc.exists_aeval_pow_ne_zero hd)
theorem Motion.restrict_finiteIndex [Group A] (h : Motion G S ρ)
    (hc : ZConnected (G : Set (GL n ℂ)))
    (hm : ∀ p a b, ρ (p, a * b) = ρ (p, a) * ρ (p, b))
    {B : Type} [Group B] (f : B →* A) [f.range.FiniteIndex] :
    Motion G S (fun t : ↥S × B => ρ (t.1, f t.2)) := by
  apply (h.pow hc (Nat.factorial_ne_zero f.range.index)).mono_right
  apply Eventually.of_forall
  intro p a
  obtain ⟨b, hb⟩ := Subgroup.pow_mem_of_index_ne_zero_of_dvd
    (Subgroup.finiteIndex_iff.mp (by infer_instance : f.range.FiniteIndex)) a
    (fun _ => Nat.dvd_factorial)
  let ρp := MonoidHom.mk' (fun x => ρ (p, x)) (hm p)
  exact ⟨b, (congrArg ρp hb).trans (_root_.map_pow ρp _ _)⟩
end OAI.NumberTheory.Transcendence.Groups
end
end

-- Drive.Engine
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Drive
open Matrix MatrixApprox Mobile.Layout
variable {K : IntermediateField ℚ ℂ} {ι : Type} [DecidableEq ι] [Fintype ι]
    {n m p A : ℕ} {J : Type} [DecidableEq J] [Fintype J]
    (D : Deck K ι n)
public structure Station where
  P : GL ι ℂ
  gal : GK K → Equiv.Perm D.H
public def Deck.terminal (V : Vertex K ι) : Station D := ⟨V.P, D.gal⟩
public abbrev Cmd := AGL ι ℤ × Equiv.Perm D.H
public def Deck.shift (v : ι → ℤ) : Cmd D := (AGL.shift v, D.move v)
variable {D}
    (ρ : AGL ι ℂ →* Matrix J J ℂ) (z y x : Station D) (V : Vertex K ι)
public def relative (g : AGL ι ℤ) : AGL ι ℂ :=
  AGL.linear y.P * AGL.map (Int.castRingHom ℂ) g * (AGL.linear x.P)⁻¹
lemma relative_mul (g f : AGL ι ℤ) :
    relative z y g * relative y x f = relative z x (g * f) := by
  simp [relative, mul_assoc]
lemma relative_one : relative x x 1 = 1 := by simp [relative]
lemma relative_terminal (g : AGL ι ℤ) :
    relative (D.terminal V) (D.terminal V) g = V.dR g := rfl
public def aimed (m : ℕ) (w : Cmd D) : Matrix (D.State m J) (D.State m J) ℂ :=
  routed (Equiv.prodCongr w.2 1) fun _ => ρ (relative y x w.1)
lemma aimed_mul (w v : Cmd D) :
    aimed ρ z y m w * aimed ρ y x m v = aimed ρ z x m (w * v) := by
  rw [aimed, aimed, routed_mul_routed, ← map_mul, relative_mul]
  rfl
lemma aimed_one : aimed ρ x x m 1 = 1 := by
  rw [aimed, Prod.fst_one, relative_one, map_one]
  exact routed_one
lemma aimed_apply (w : Cmd D) (h' b' j' h b j) :
    aimed ρ y x m w ((h', b'), j') ((h, b), j) =
      if h' = w.2 h ∧ b' = b then ρ (relative y x w.1) j' j else 0 := by
  simp [aimed, routed]
lemma aimed_shift (v : ι → ℤ) :
    aimed ρ (D.terminal V) (D.terminal V) m (D.shift v) = D.ideal V ρ m v := by
  ext ⟨⟨_,_⟩,_⟩ ⟨⟨_,_⟩,_⟩
  rw [aimed_apply]
  rfl
public def Station.galIndex (σ : GK K) : Equiv.Perm (D.State m J) :=
  Equiv.prodCongr (Equiv.prodCongr (x.gal σ) 1) 1
public def Covariant (M : Matrix (D.State m J) (D.State m J) qbar) : Prop :=
  ∀ (σ : GK K) i j, (σ : GQ) (M i j) =
    M (y.galIndex σ i) (x.galIndex σ j)
public def Localized (B : ℕ) (M : Matrix (D.State m J) (D.State m J) ℂ) : Prop :=
  ∀ a b, ∃ t : ℂ, (t ≠ 0 → D.center B a.1 = D.center B b.1) ∧
    blk M a b = t • ρ (relative y x (D.tile B a.1 * (D.tile B b.1)⁻¹))
omit [Fintype J] in
lemma Covariant.one :
    Covariant x x (1 : Matrix (D.State m J) (D.State m J) qbar) := by
  intro σ i j
  by_cases h : i = j <;> simp [Matrix.one_apply, h]
lemma Localized.one (B : ℕ) :
    Localized ρ x x B (1 : Matrix (D.State m J) (D.State m J) ℂ) := by
  intro a b
  rw [blk_one]
  split
  · subst b
    exact ⟨1, fun _ => rfl, by simp [relative_one]⟩
  · exact ⟨0, by simp⟩
variable {ρ z y x V} {B : ℕ}
omit [DecidableEq J] in
lemma Covariant.mul {M N : Matrix (D.State m J) (D.State m J) qbar}
    (hM : Covariant z y M) (hN : Covariant y x N) :
    Covariant z x (M * N) := by
  intro σ i j
  rw [Matrix.mul_apply, Matrix.mul_apply, map_sum]
  exact Fintype.sum_equiv (y.galIndex σ) _ _ fun k => by rw [map_mul, hM, hN]
lemma Localized.mul {M N : Matrix (D.State m J) (D.State m J) ℂ}
    (hM : Localized ρ z y B M) (hN : Localized ρ y x B N) :
    Localized ρ z x B (M * N) := by
  intro a b
  choose t ht ht' using hM a
  choose u hu hu' using fun c => hN c b
  refine ⟨∑ c, t c * u c, fun h => ?_, ?_⟩
  · obtain ⟨c, _, hc⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    exact (ht c (left_ne_zero_of_mul hc)).trans (hu c (right_ne_zero_of_mul hc))
  · rw [blk_mul, Finset.sum_smul]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [ht', hu', smul_mul_assoc, mul_smul_comm, smul_smul, ← map_mul, relative_mul]
    simp [mul_assoc]
omit [DecidableEq J] [Fintype J] in
lemma Covariant.invariant {M : Matrix (D.State m J) (D.State m J) qbar}
    (h : Covariant (D.terminal V) (D.terminal V) M) : D.Invariant M :=
  fun σ h' b' j' k b j => h σ ((h', b'), j') ((k, b), j)
lemma Localized.localizes {M : Matrix (D.State m J) (D.State m J) ℂ}
    (h : Localized ρ (D.terminal V) (D.terminal V) B M) :
    D.Localizes V ρ B M := by
  intro h' b' k b
  obtain ⟨t, ht, h⟩ := h (h', b') (k, b)
  exact ⟨t, ht, fun j' j => congrFun (congrFun h j') j⟩
public structure Engine (V : Vertex K ι) (D : Deck K ι n)
    (ρ : AGL ι ℂ →* Matrix J J ℂ) (p A m : ℕ) (H : ℝ) : Prop where
  p_one : 1 ≤ p
  m_one : 1 ≤ m
  cost : m ≤ H
  dim : Real.log (Fintype.card (D.State m J)) + 2 ≤ m
  move_add : ∀ u v, D.move (u + v) = D.move u * D.move v
namespace Engine
variable {H : ℝ} (e : Engine V D ρ p A m H)
public def Run (_e : Engine V D ρ p A m H) (l : ℕ) (y x : Station D) (w : Cube ι A → Cmd D) : Prop :=
  ∃ M : Cube ι A → Matrix (D.State m J) (D.State m J) qbar,
    (∀ a, Covariant y x (M a)) ∧
    MatHeight (l * H) M ∧
    (∀ a, MatSmall ((l : ℝ) * m) ((M a).map qbar.val)) ∧
    (∀ a, Near 0 ((l : ℝ) * m - (p : ℝ) * m)
      ((M a).map qbar.val) (aimed ρ y x m (w a))) ∧
    ∀ a {B : ℕ}, 2 ≤ B → B ≤ A → (∀ i, (a.1 i).natAbs ≤ B) →
      ∃ L, Localized ρ y x B L ∧
        Near ((l : ℝ) * Fintype.card (D.State m J) / ((p : ℝ) * B))
          ((l : ℝ) * m - (p : ℝ) * B * m) ((M a).map qbar.val) L
lemma atom {w : Cube ι A → Cmd D}
    (M : Cube ι A → Matrix (D.State m J) (D.State m J) qbar)
    (cov : ∀ a, Covariant y x (M a))
    (ht : MatHeight H M)
    (size : ∀ a, MatSmall ((m : ℝ) - 1) (ρ (relative y x (w a).1)))
    (ref : ∀ a, MatSmall (-((p : ℝ) * m))
      ((M a).map qbar.val - aimed ρ y x m (w a)))
    (loc : ∀ a {B : ℕ}, 2 ≤ B → B ≤ A → (∀ i, (a.1 i).natAbs ≤ B) →
      ∃ L, Localized ρ y x B L ∧
        Near ((Fintype.card (D.State m J) : ℝ) / ((p : ℝ) * B))
          (-((p : ℝ) * B * m)) ((M a).map qbar.val) L) :
    e.Run 1 y x w := by
  refine ⟨M, cov, by simpa, ?_, ?_, ?_⟩
  · intro a
    have hm : (1 : ℝ) ≤ m := by exact_mod_cast e.m_one
    have h : MatSmall ((m : ℝ) - 1) (aimed ρ y x m (w a)) := by
      rintro ⟨⟨_, _⟩, _⟩ ⟨⟨_, _⟩, _⟩
      rw [aimed_apply]
      split
      · exact size _ _ _
      · rw [norm_zero]; positivity
    have hh := (ref a).add h
    rw [sub_add_cancel, max_eq_right] at hh
    · simpa using hh
    · exact (neg_nonpos.mpr (by positivity)).trans (sub_nonneg.mpr hm)
  · intro a
    exact (ref a).near.mono le_rfl (by rw [sub_eq_add_neg]; exact le_add_of_nonneg_left (by positivity))
  · intro a B hb hba ha
    obtain ⟨L, h, h'⟩ := loc a hb hba ha
    exact ⟨L, h, h'.mono (by simp)
      (by rw [sub_eq_add_neg]; exact le_add_of_nonneg_left (by positivity))⟩
lemma idle (x : Station D) : e.Run 0 x x (fun _ => 1) := by
  refine ⟨fun _ => 1, fun _ => .one _, ?_, ?_, ?_, ?_⟩
  all_goals simp only [Nat.cast_zero, zero_mul]
  · exact MatHeight.one
  all_goals intro a; rw [Matrix.map_one _ (map_zero _) (map_one _)]
  · exact MatSmall.one
  · rw [aimed_one]
    exact Near.refl _ _
  · intro B _ _ _
    rw [zero_div]
    exact ⟨_, .one _ _ _, Near.refl _ _⟩
variable {e} {l r : ℕ}
lemma Run.mul {w v : Cube ι A → Cmd D}
    (h : e.Run l z y w) (h' : e.Run r y x v) :
    e.Run (l + r + 1) z x (fun a => w a * v a) := by
  obtain ⟨M, cm, hm, sm, rm, lm⟩ := h
  obtain ⟨N, cn, hn, sn, rn, ln⟩ := h'
  refine ⟨fun a => M a * N a, fun a => (cm a).mul (cn a), ?_, ?_, ?_, ?_⟩
  · exact (hm.mul hn).mono (by push_cast; linarith only [e.cost, e.dim])
  all_goals intro a; rw [Matrix.map_mul]
  · exact ((sm a).mul (sn a)).mono (by push_cast; linarith only [e.dim])
  · rw [← aimed_mul ρ z y x]
    exact ((rm a).mul_precision (rn a) (sm a) (sn a) (by positivity)).mono
      (by simp) (by push_cast; linarith only [e.dim])
  · intro B hb hba ha
    obtain ⟨L, hL, hL'⟩ := lm a hb hba ha
    obtain ⟨R, hR, hR'⟩ := ln a hb hba ha
    refine ⟨_, hL.mul hR, (hL'.mul_precision hR' (sm a) (sn a) (by positivity)).mono ?_ ?_⟩
    · rw [← add_div, ← add_mul]
      push_cast
      gcongr 2
      exact le_add_of_nonneg_right zero_le_one
    · push_cast
      linarith only [e.dim]
public def Shifts (e : Engine V D ρ p A m H) (l : ℕ) (u : Cube ι A → ι → ℤ) : Prop :=
  e.Run l (D.terminal V) (D.terminal V) (fun a => D.shift (u a))
lemma Shifts.zero : e.Shifts 0 (fun _ => 0) := by
  unfold Shifts
  have h : D.move 0 = 1 := by simpa using (e.move_add 0 0).symm
  have h' : D.shift 0 = 1 := Prod.ext (by simp [Deck.shift]) h
  simpa only [h'] using e.idle (D.terminal V)
lemma Shifts.add {u v : Cube ι A → ι → ℤ}
    (hu : e.Shifts l u) (hv : e.Shifts r v) :
    e.Shifts (l + r + 1) (fun a => u a + v a) := by
  have h (a b) : D.shift (a + b) = D.shift a * D.shift b :=
    Prod.ext (AGL.shift_add _ _) (e.move_add _ _)
  unfold Shifts
  simp_rw [h]
  exact Run.mul hu hv
lemma shifts_sum {I : Type*} [Fintype I] {u : I → Cube ι A → ι → ℤ}
    (hu : ∀ i, e.Shifts l (u i)) :
    e.Shifts ((l + 1) * Fintype.card I) (fun a => ∑ i, u i a) := by
  classical
  rw [← Finset.card_univ]
  induction (Finset.univ : Finset I) using Finset.induction_on with
  | empty => simpa using (Shifts.zero (e := e))
  | @insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    rw [Finset.card_insert_of_notMem hi]
    convert (hu i).add ih using 1
    ring
lemma gate {k c d : ℕ} (shift : e.Shifts l (fun a => a.1))
    (hp : l + k + 1 ≤ p) (hc : l * H ≤ c * m * Real.log ((n : ℝ) * d * A)) :
    Nonempty (Gate V D ρ k c A d m) := by
  obtain ⟨M, cov, ht, -, ref, loc⟩ := shift
  refine ⟨⟨M, fun a => (cov a).invariant, ht.affineHeight_le.trans hc, ?_, ?_⟩⟩
  · intro a
    rw [← aimed_shift]
    refine (ref a).small.mono ?_
    rw [← neg_mul, ← sub_mul]
    gcongr
    rw [sub_le_iff_le_add', ← sub_eq_add_neg, le_sub_iff_add_le]
    exact_mod_cast show l + k ≤ p by omega
  · intro a B hb hba ha
    obtain ⟨L, hL, hL'⟩ := loc a hb hba ha
    have hp0 : (0 : ℝ) < p := by exact_mod_cast e.p_one
    refine ⟨L, hL.localizes, hL'.mono ?_ ?_⟩
    · calc
        _ ≤ (p : ℝ) * Fintype.card (D.State m J) / ((p : ℝ) * B) := by
          gcongr
          omega
        _ = _ := mul_div_mul_left _ _ hp0.ne'
    · rw [← neg_mul, ← sub_mul]
      gcongr
      rw [sub_le_iff_le_add', ← sub_eq_add_neg, le_sub_iff_add_le]
      norm_cast
      calc
        l + B ≤ (l + 1) * B := by
          rw [add_mul, one_mul]
          gcongr
          exact Nat.le_mul_of_pos_right _ (by omega)
        _ ≤ p * B := by gcongr; omega
end Engine
end OAI.NumberTheory.Transcendence.Drive
end
end
end

-- Drive.Spectator
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Drive
open Matrix MatrixApprox
variable {R X S T : Type*} [DecidableEq S] (e : T ≃ X × S)
public def withSpectator [Zero R] (M : Matrix X X R) : Matrix T T R :=
  (blockDiagonal (fun _ => M)).submatrix e e
lemma withSpectator_apply [Zero R] (M : Matrix X X R) (i j) :
    withSpectator e M i j = if (e i).2 = (e j).2 then M (e i).1 (e j).1 else 0 :=
  blockDiagonal_apply (fun _ => M) (e i) (e j)
lemma withSpectator_map [Zero R] {R' : Type*} [Zero R']
    (M : Matrix X X R) (f : R → R') (hf : f 0 = 0) :
    (withSpectator e M).map f = withSpectator e (M.map f) := by
  ext
  simp only [Matrix.map_apply, withSpectator_apply, apply_ite f, hf]
lemma withSpectator_height [Field R] [CharZero R] [Algebra.IsAlgebraic ℚ R]
    {A : Type*} {M : A → Matrix X X R} {H : ℝ} (h : MatHeight H M) :
    MatHeight H (fun a => withSpectator e (M a)) := by
  apply h.restrict
  intro a i j
  rw [withSpectator_apply]
  split
  · exact fun _ => ⟨_, _, _, rfl⟩
  · simp
variable [NormedField R] {M N : Matrix X X R} {b p : ℝ}
lemma withSpectator_ref (h : MatSmall p (M - N)) :
    MatSmall p (withSpectator e M - withSpectator e N) := by
  intro i j
  rw [Matrix.sub_apply, withSpectator_apply, withSpectator_apply]
  split
  · exact h _ _
  · simp only [sub_self, norm_zero]
    positivity
lemma withSpectator_loc [Fintype X] [Fintype S] [Fintype T]
    (h : Near (Fintype.card X / b) p M N) :
    Near (Fintype.card T / b) p (withSpectator e M) (withSpectator e N) := by
  rw [Fintype.card_congr e, Fintype.card_prod, Nat.cast_mul, mul_comm, mul_div_assoc]
  simpa only [withSpectator, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using
    (Near.blockDiagonal (fun _ : S => h)).submatrix e e
end OAI.NumberTheory.Transcendence.Drive
end
end
end

-- Drive.Scale
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Drive
open Matrix MatrixApprox
variable {n d A c m : ℕ}
public structure Scale (n d A c m : ℕ) : Prop where
  n_ge : 2 ≤ n
  d_ge : 2 ≤ d
  a_ge : 2 ≤ A
  c_ge : 2 ≤ c
  m_ge : (n * d * A)^c ≤ m
public def budget (n d A c m : ℕ) : ℝ := c * m * Real.log ((n : ℝ) * d * A)
lemma two_pow_expand (p : ℕ) {x : ℕ} (hx : 2 ≤ x) : p * x ≤ x^(p+1) := by
  rw [pow_succ]
  gcongr
  exact (Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_left hx _)
lemma exp_expand {x y p c C : ℕ} (hx : 1 ≤ x) (hy : y ≤ x^p) (hc : p * c ≤ C) :
    y^c ≤ x^C := calc
  _ ≤ (x^p)^c := Nat.pow_le_pow_left hy _
  _ = x^(p*c) := (pow_mul ..).symm
  _ ≤ x^C := Nat.pow_le_pow_right hx hc
namespace Scale
variable (s : Scale n d A c m)
include s
lemma base : 8 ≤ n * d * A :=
  Nat.mul_le_mul (Nat.mul_le_mul s.n_ge s.d_ge) s.a_ge
lemma two : 2 ≤ n * d * A := le_trans (by decide) s.base
lemma one : 1 ≤ n * d * A := le_trans (by decide) s.two
lemma log : 1 ≤ Real.log ((n : ℝ) * d * A) := by
  have h : (8 : ℝ) ≤ n * d * A := by exact_mod_cast s.base
  exact (Real.le_log_iff_exp_le (by positivity)).2 ((le_of_lt Real.exp_one_lt_three).trans
    (le_trans (by norm_num) h))
lemma cost : m ≤ budget n d A c m := by
  have hc : (1 : ℝ) ≤ c := by exact_mod_cast (le_trans (by decide : 1 ≤ 2) s.c_ge)
  simpa [budget] using mul_le_mul (mul_le_mul_of_nonneg_right hc (show 0 ≤ (m : ℝ) by positivity))
    s.log zero_le_one (by positivity)
lemma sixtyfour : 64 ≤ m := by
  rw [show 64 = 8^2 by rfl]
  refine le_trans ?_ s.m_ge
  exact (Nat.pow_le_pow_left s.base _).trans (Nat.pow_le_pow_right s.one s.c_ge)
lemma room {t : ℕ} (ht : t + 1 ≤ c) : t * (n * d * A) ≤ m :=
  ((two_pow_expand t s.two).trans (Nat.pow_le_pow_right s.one ht)).trans s.m_ge
lemma shift_room {f : ℝ} {t : ℕ} (hf : f ≤ t) (ht : t + 2 ≤ c) :
    (d : ℝ) * (1 + f * A) ≤ m - 1 := by
  rw [le_sub_iff_add_le]
  calc
    _ ≤ (d : ℝ) * (1 + (t:ℝ) * A) + 1 := by gcongr
    _ ≤ _ := by
      norm_cast
      refine le_trans ?_ (s.room (t := t+1) ht)
      have h₁ : 1 ≤ d := le_trans (by decide) s.d_ge
      have h₂ : 1 ≤ n := le_trans (by decide) s.n_ge
      calc
        _ = d + 1 + t * (d*A) := by ring
        _ ≤ d * A + t * (d*A) := by
          gcongr 1
          exact (show d + 1 ≤ d * 2 by omega).trans (Nat.mul_le_mul_left _ s.a_ge)
        _ = (t+1) * (1*d*A) := by ring
        _ ≤ _ := by gcongr
lemma degree : 4 * d ≤ m := calc
  _ = 1 * (2*d*2) := by ring
  _ ≤ 1 * (n*d*A) := Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul_right _ s.n_ge) s.a_ge)
  _ ≤ m := s.room s.c_ge
lemma expand {y p C : ℕ} (hy : y ≤ (n*d*A)^p) (hc : p*C ≤ c) : y^C ≤ m :=
  (exp_expand s.one hy hc).trans s.m_ge
lemma pay {y : ℝ} {p C : ℕ} (hy0 : 0 < y)
    (hy : y ≤ ((n:ℝ)*d*A)^p) (hc : p*C ≤ c) :
    C * m * Real.log y ≤ budget n d A c m := calc
  _ ≤ C * m * (p * Real.log ((n:ℝ)*d*A)) :=
    mul_le_mul_of_nonneg_left (by simpa [Real.log_pow] using Real.log_le_log hy0 hy) (by positivity)
  _ = ((p:ℝ)*C) * m * Real.log ((n:ℝ)*d*A) := by ring
  _ ≤ _ :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity))
      (zero_le_one.trans s.log)
lemma dim {h j : ℕ} (hh : h ≤ (n*A)^c) (hj : (j : ℝ) ≤ Real.exp d) :
    Real.log (↑(h*m*j : ℕ)) + 2 ≤ m := by
  have hm : (64 : ℝ) ≤ m := by exact_mod_cast s.sixtyfour
  have he : (m : ℝ) ≤ Real.exp ((m:ℝ)/4) := by
    rw [show (m:ℝ)/4 = m/8 + m/8 by ring, Real.exp_add]
    have h : (m:ℝ)/8 ≤ Real.exp ((m:ℝ)/8) :=
      (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
    exact le_trans (by nlinarith only [hm]) (mul_self_le_mul_self (by positivity) h)
  have hd : (d : ℝ) ≤ (m:ℝ)/4 := by
    rw [le_div_iff₀ (by norm_num : (0:ℝ)<4), mul_comm]
    exact_mod_cast s.degree
  have hh' : h ≤ m :=
    hh.trans ((Nat.pow_le_pow_left (Nat.mul_le_mul_right _
      (Nat.le_mul_of_pos_right _ (lt_of_lt_of_le (by decide) s.d_ge))) _).trans s.m_ge)
  rcases Nat.eq_zero_or_pos (h*m*j) with hz|hz
  · rw [hz, Nat.cast_zero, Real.log_zero]
    linarith only [hm]
  rw [← le_sub_iff_add_le, Real.log_le_iff_le_exp (by positivity)]
  push_cast
  calc
    _ ≤ Real.exp ((m:ℝ)/4) * Real.exp ((m:ℝ)/4) * Real.exp d :=
      mul_le_mul (mul_le_mul ((Nat.cast_le.mpr hh').trans he) he (by positivity) (by positivity))
        hj (by positivity) (by positivity)
    _ ≤ _ := by
      rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
      linarith only [hd, hm]
end Scale
variable {K : IntermediateField ℚ ℂ} {ι : Type} [DecidableEq ι] [Fintype ι]
    {V : Vertex K ι} {D : Deck K ι n}
lemma Deck.Good.mono_cost [NeZero n] (h : D.Good V c A)
    (hA : 2 ≤ A) {c' : ℕ} (h' : c ≤ c') : D.Good V c' A := by
  have hn := NeZero.pos n
  exact { h with
    card := h.card.trans (Nat.pow_le_pow_right (by positivity) h')
    small := fun hB hBA i z => (h.small hB hBA i z).trans (Nat.pow_le_pow_right (by omega) h') }
lemma ready_of_runs {Q : Prop} (l : ℕ)
    (h : ∀ p : ℕ, 1 ≤ p → ∃ c : ℕ, 2 ≤ c ∧
     ∀ {n A : ℕ} [NeZero n], 2 ≤ n → 2 ≤ A → ∃ D : Deck K ι n,
       D.Good V c A ∧ (Q → D.threshold = 0) ∧
       ∀ {J : Type} [DecidableEq J] [Fintype J] {ρ : AGL ι ℂ →* Matrix J J ℂ}
         {d m : ℕ}, Scale n d A c m → D.threshold ≤ m → SmallRep d ρ →
         ∀ e : Engine V D ρ p A m (budget n d A c m),
           e.Shifts l (fun a => a.1)) :
    V.Ready Q := by
  intro k
  let p := l + k + 1
  have hp : 1 ≤ p := Nat.zero_lt_succ _
  obtain ⟨c, hc, h⟩ := h p hp
  have hc' : c ≤ (l+1) * c := Nat.le_mul_of_pos_left _ (by omega)
  refine ⟨_, hc.trans hc', ?_⟩
  intro n A _ hn hA
  obtain ⟨D, hg, ht, hr⟩ := h hn hA
  refine ⟨D, hg.mono_cost hA hc', ht, ?_⟩
  intro J _ _ d m ρ hd hm ht' hρ
  have s : Scale n d A c m :=
    ⟨hn, hd, hA, hc, (Nat.pow_le_pow_right (by positivity) hc').trans hm⟩
  have e : Engine V D ρ p A m (budget n d A c m) := by
    refine ⟨hp, le_trans (by decide) s.sixtyfour, s.cost, ?_, hg.move_add⟩
    simpa only [Deck.State, Fintype.card_prod, Fintype.card_fin] using s.dim hg.card hρ.card
  refine Engine.gate (hr s ht' hρ e) le_rfl ?_
  push_cast
  rw [mul_assoc ((l:ℝ)+1), mul_assoc ((l:ℝ)+1)]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
    ((Nat.cast_nonneg' m).trans s.cost)
end OAI.NumberTheory.Transcendence.Drive
end
end
end

namespace OMA.R_mo_281938_R2_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1

def H1 : Prop :=
  OAI.NumberTheory.Transcendence.Drive.Closure ∧
  OAI.NumberTheory.Transcendence.Exponential.Displacement.CancelToChar

def H2 : Prop :=
  OAI.NumberTheory.Transcendence.Drive.Closure →
  OAI.NumberTheory.Transcendence.Exponential.Displacement.CancelToChar →
  OAI.NumberTheory.Transcendence.Curves.Cover.WindowKit →
  OAI.NumberTheory.Transcendence.Curves.Cover.HasTransferQual →
  OAI.NumberTheory.Transcendence.Curves.Continuation.ContinuationClaim →
  OAI.NumberTheory.Transcendence.Exponential.Probe.NoPacket →
  OAI.NumberTheory.Transcendence.Exponential.LogAI.{0}

theorem main : H1 → H2 → OMA.R_mo_281938_R2_H3_R1_H2_R1_H2_R1_H2_R1.H3 :=
  fun hc hLog => hLog hc.1 hc.2

end OMA.R_mo_281938_R2_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1
