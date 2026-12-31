import OMAReductions.R_arxiv_2208_13356_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-!
Adapted under Apache License 2.0 from OpenAI, openai/math
(https://github.com/openai/math, commit 0364b3e06d1c3b91010358658966a9ae79491f15,
path lean/OAI/NumberTheory/PiExponent, license Apache-2.0).
-/

-- === MOD: OAI.NumberTheory.PiExponent.Cohomology.FiniteSupportCohomology ===
section
namespace OAI

noncomputable section

namespace PiExponentSeshadri.FiniteSupport

section
open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry
lemma discrete_restriction_surjective {X : TopCat.{0}} [DiscreteTopology X]
    (F : X.Sheaf AddCommGrpCat.{0}) {U V : Opens X} (i : V ⟶ U) :
    Function.Surjective (F.obj.map i.op) := by
  classical
  intro s
  let W : Opens X := ⟨(U : Set X) \ V, isOpen_discrete _⟩
  let D : Bool → Opens X := fun b => if b then V else W
  let e : ∀ b, D b ⟶ U := fun b => homOfLE (by
    cases b
    · exact fun x hx => hx.1
    · exact i.le)
  have hcover : U ≤ ⨆ b, D b := by
    intro x hx
    by_cases hV : x ∈ V
    · exact Opens.mem_iSup.mpr ⟨true,hV⟩
    · exact Opens.mem_iSup.mpr ⟨false,hx,hV⟩
  let t : ∀ b, F.obj.obj (op (D b)) := fun b => match b with
    | true => s
    | false => 0
  have hc : TopCat.Presheaf.IsCompatible F.obj D t := by
    intro b c
    cases b <;> cases c
    · rfl
    · have h : D false ⊓ D true = ⊥ := by
        ext x
        change ((x ∈ U ∧ x ∉ V) ∧ x ∈ V) ↔ False
        tauto
      let : Subsingleton (F.obj.obj (op (D false ⊓ D true))) :=
        AddCommGrpCat.subsingleton_of_isZero (F.isTerminalOfEqEmpty h).isZero
      exact Subsingleton.elim _ _
    · have h : D true ⊓ D false = ⊥ := by
        ext x
        change (x ∈ V ∧ x ∈ U ∧ x ∉ V) ↔ False
        tauto
      let : Subsingleton (F.obj.obj (op (D true ⊓ D false))) :=
        AddCommGrpCat.subsingleton_of_isZero (F.isTerminalOfEqEmpty h).isZero
      exact Subsingleton.elim _ _
    · rfl
  obtain ⟨a,ha,_⟩ := F.existsUnique_gluing' D U e hcover t hc
  exact ⟨a,ha true⟩

lemma discrete_flasque {X : TopCat.{0}} [DiscreteTopology X]
    (F : X.Sheaf AddCommGrpCat.{0}) : F.IsFlasque where
  epi i := (AddCommGrpCat.epi_iff_surjective _).mpr
    (discrete_restriction_surjective F i.unop)

variable {X Y : Scheme.{0}}

lemma proper_finite_discrete (p : X ⟶ Spec (CommRingCat.of ℂ))
    [IsProper p] [Finite X] : DiscreteTopology X := by
  let : IsFinite p := Geometry.proper_finite_scheme_isFinite p
  have he : p ⁻¹' ({⟨⊥, Ideal.isPrime_bot⟩} : Set (Spec (CommRingCat.of ℂ))) = Set.univ := by
    ext x
    simp only [Set.mem_preimage, Set.mem_univ, iff_true]
    exact Subsingleton.elim _ _
  have h := p.isDiscrete_preimage_singleton (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum ℂ)
  rw [he] at h
  exact isDiscrete_univ_iff.mp h

lemma pushforward_flasque (f : X ⟶ Y) [DiscreteTopology X] (M : X.Modules) :
    TopCat.Sheaf.IsFlasque ((SheafOfModules.toSheaf Y.ringCatSheaf).obj
      ((Scheme.Modules.pushforward f).obj M)) where
  epi i := by
    apply (AddCommGrpCat.epi_iff_surjective _).mpr
    exact discrete_restriction_surjective
      ((SheafOfModules.toSheaf X.ringCatSheaf).obj M)
      ((Opens.map f.base).map i.unop)

theorem finite_pushforward_ext_zero (p : X ⟶ Spec (CommRingCat.of ℂ))
    [IsProper p] [Finite X] (f : X ⟶ Y) (M : X.Modules) (n : ℕ)
    (z : Geometry.cohomology ((Scheme.Modules.pushforward f).obj M) (n+1)) : z = 0 := by
  let : DiscreteTopology X := proper_finite_discrete p
  let := pushforward_flasque f M
  exact FlasqueCohomology.flasque_ext_zero Y.ringCatSheaf n _ z

public def pushforwardUnitSections (f : X ⟶ Y) (g : Y ⟶ Spec (CommRingCat.of ℂ)) :
    let _ : Module ℂ Γ((Scheme.Modules.pushforward f).obj (Geometry.structureSheaf X),⊤) :=
      Module.compHom _ (Geometry.baseScalars g)
    let _ : Algebra ℂ Γ(X,⊤) := (Geometry.baseScalars (f ≫ g)).toAlgebra
    Γ((Scheme.Modules.pushforward f).obj (Geometry.structureSheaf X),⊤) ≃ₗ[ℂ] Γ(X,⊤) := by
  dsimp only
  letI : Module ℂ Γ((Scheme.Modules.pushforward f).obj (Geometry.structureSheaf X),⊤) :=
    Module.compHom _ (Geometry.baseScalars g)
  letI : Algebra ℂ Γ(X,⊤) := (Geometry.baseScalars (f ≫ g)).toAlgebra
  refine { Equiv.refl _ with map_add' := fun _ _ => rfl, map_smul' := ?_ }
  intro r a
  change Γ(X,⊤) at a
  change (f.appTop) (Geometry.baseScalars g r) * a = Geometry.baseScalars (f ≫ g) r * a
  congr 1

theorem finite_pushforward_euler (f : X ⟶ Y) (g : Y ⟶ Spec (CommRingCat.of ℂ))
    [IsProper (f ≫ g)] [Finite X] (d : ℕ) :
    Geometry.eulerCharacteristic g d
      ((Scheme.Modules.pushforward f).obj (Geometry.structureSheaf X)) =
      let _ : Algebra ℂ Γ(X,⊤) := (Geometry.baseScalars (f ≫ g)).toAlgebra
      (Module.finrank ℂ Γ(X,⊤) : ℤ) := by
  let M := (Scheme.Modules.pushforward f).obj (Geometry.structureSheaf X)
  unfold Geometry.eulerCharacteristic
  rw [Finset.sum_eq_single 0]
  · simp only [pow_zero, one_mul, Geometry.cohomologyDimension_zero]
    let : Module ℂ Γ(M,⊤) := Module.compHom _ (Geometry.baseScalars g)
    let : Algebra ℂ Γ(X,⊤) := (Geometry.baseScalars (f ≫ g)).toAlgebra
    exact_mod_cast (pushforwardUnitSections f g).finrank_eq
  · intro n hn hn0
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn0
    have : Subsingleton (Geometry.cohomology M (m+1)) :=
      ⟨fun x y => (finite_pushforward_ext_zero (f ≫ g) f _ m x).trans
        (finite_pushforward_ext_zero (f ≫ g) f _ m y).symm⟩
    simp [Geometry.cohomologyDimension, Module.finrank_zero_of_subsingleton]
  · simp

end

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry PiExponentSeshadri.Geometry
variable {X Y : Scheme.{0}}

theorem finite_pushforward_finiteDimensional (f : X ⟶ Y)
    (g : Y ⟶ Spec (CommRingCat.of ℂ)) [IsProper (f ≫ g)] [Finite X] (n : ℕ) :
    let M := (Scheme.Modules.pushforward f).obj (structureSheaf X)
    let _ := Module.compHom (cohomology M n) (baseScalars g)
    FiniteDimensional ℂ (cohomology M n) := by
  let M := (Scheme.Modules.pushforward f).obj (structureSheaf X)
  let := Module.compHom (cohomology M n) (baseScalars g)
  cases n with
  | zero =>
    let : Module ℂ Γ(M,⊤) := Module.compHom _ (baseScalars g)
    let : Algebra ℂ Γ(X,⊤) := (baseScalars (f ≫ g)).toAlgebra
    let : FiniteDimensional ℂ Γ(X,⊤) := proper_finite_functions (f ≫ g)
    let e := (cohomologyZeroSections g M).trans (pushforwardUnitSections f g)
    exact Module.Finite.of_surjective e.symm.toLinearMap e.symm.surjective
  | succ n =>
    let : Subsingleton (cohomology M (n+1)) :=
      ⟨fun x y => (finite_pushforward_ext_zero (f ≫ g) f _ n x).trans
        (finite_pushforward_ext_zero (f ≫ g) f _ n y).symm⟩
    infer_instance

end PiExponentSeshadri.FiniteSupport

end

end OAI
end

-- === MOD: OAI.NumberTheory.PiExponent.Cohomology.FiniteLineEuler ===
section
namespace OAI

noncomputable section

namespace PiExponentSeshadri.Geometry
open AlgebraicGeometry CategoryTheory TopologicalSpace
variable {X : Scheme.{0}}

public def overFrame {M : X.Modules} {U : X.Opens}
    (e : M.restrict U.ι ≅ structureSheaf U.toScheme) :
    M.over U ≅ SheafOfModules.unit (X.ringCatSheaf.over U) :=
  (Scheme.Modules.overEquiv U).fullyFaithfulFunctor.preimageIso
    ((Scheme.Modules.overFunctorEquiv U).app M ≪≫ e ≪≫
      (Opens.sheafOfModulesEquivOverUnit U X.ringCatSheaf).symm)
end PiExponentSeshadri.Geometry

namespace PiExponentSeshadri.FiniteSupport

section
open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry
open PiExponentSeshadri.Geometry
variable {X : Scheme.{0}} [DiscreteTopology X]

public def pointOpen (x : X) : X.Opens := ⟨{x}, isOpen_discrete _⟩

lemma pointOpen_basis : Opens.IsBasis (Set.range (pointOpen (X := X))) := by
  apply Opens.isBasis_iff_nbhd.mpr
  intro U x hx
  exact ⟨pointOpen x, ⟨x,rfl⟩, rfl, fun y hy => by cases hy; exact hx⟩

public def pointFrame (L : LineBundle X) (x : X) :
    L.sheaf.val.obj (op (pointOpen x)) ≅
      (structureSheaf X).val.obj (op (pointOpen x)) := by
  let U := (L.locallyRankOne x).choose
  have hx := (L.locallyRankOne x).choose_spec.1
  let e := (L.locallyRankOne x).choose_spec.2.some
  let h : pointOpen x ≤ U := fun y hy => by cases hy; exact hx
  let e' := overFrame e
  exact (SheafOfModules.evaluation (X.ringCatSheaf.over U) (op (Over.mk (homOfLE h)))).mapIso e'

theorem lineBundle_trivial (L : LineBundle X) : Nonempty (L.sheaf ≅ structureSheaf X) := by
  classical
  let F : TopCat.Sheaf AddCommGrpCat.{0} X.toTopCat :=
    (SheafOfModules.toSheaf.{0} X.ringCatSheaf).obj L.sheaf
  let B := pointOpen (X := X)
  let t : ∀ x, Γ(L.sheaf,B x) := fun x => (pointFrame L x).inv (1 : Γ(X,B x))
  have hc : TopCat.Presheaf.IsCompatible F.obj B t := by
    intro x y
    by_cases h : x = y
    · subst y; rfl
    · have he : B x ⊓ B y = ⊥ := by
        ext z
        change (z = x ∧ z = y) ↔ False
        constructor
        · rintro ⟨rfl,h'⟩; exact h h'
        · tauto
      let : Subsingleton (F.obj.obj (op (B x ⊓ B y))) :=
        AddCommGrpCat.subsingleton_of_isZero (F.isTerminalOfEqEmpty he).isZero
      exact Subsingleton.elim _ _
  have hcover : (⊤ : X.Opens) ≤ ⨆ x, B x := by
    intro x _
    exact Opens.mem_iSup.mpr ⟨x,rfl⟩
  obtain ⟨a,ha,_⟩ := F.existsUnique_gluing' B ⊤ (fun _ => homOfLE le_top) hcover t hc
  let s : structureSheaf X ⟶ L.sheaf :=
    (FlasqueCohomology.globalHomEquiv X.ringCatSheaf L.sheaf).symm a
  have hs (x : X) : s.val.app (op (B x)) = (pointFrame L x).inv := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro r
    change Γ(X,B x) at r
    have hs1 : s.val.app (op (B x)) (1 : Γ(X,B x)) = t x := by
      have htop : s.app ⊤ (1 : Γ(X,⊤)) = a :=
        (FlasqueCohomology.globalHomEquiv X.ringCatSheaf L.sheaf).apply_symm_apply a
      have hn := CategoryTheory.congr_fun (s.mapPresheaf.naturality
        (homOfLE (show B x ≤ ⊤ from le_top)).op) (1 : Γ(X,⊤))
      change s.app (B x) (X.presheaf.map (homOfLE le_top).op 1) =
        L.sheaf.presheaf.map (homOfLE le_top).op (s.app ⊤ (1 : Γ(X,⊤))) at hn
      have hax : L.sheaf.presheaf.map (homOfLE (show B x ≤ ⊤ from le_top)).op a = t x := ha x
      have hn' : s.app (B x) (1 : Γ(X,B x)) =
          L.sheaf.presheaf.map (homOfLE le_top).op a := by
        simpa only [map_one, htop] using hn
      exact hn'.trans hax
    let : Module Γ(X,B x) (L.sheaf.val.obj (op (B x))) :=
      (L.sheaf.val.obj (op (B x))).isModule
    calc
      s.val.app (op (B x)) r = r • s.val.app (op (B x)) (1 : Γ(X,B x)) := by
        exact (congrArg (s.val.app (op (B x))) (mul_one r).symm).trans
          ((s.val.app (op (B x))).hom.map_smul r (1 : Γ(X,B x)))
      _ = r • (pointFrame L x).inv (1 : Γ(X,B x)) := by rw [hs1]
      _ = (pointFrame L x).inv r := by
        exact ((pointFrame L x).inv.hom.map_smul r (1 : Γ(X,B x))).symm.trans
          (congrArg (pointFrame L x).inv (mul_one r))
  have hiso : IsIso ((SheafOfModules.toSheaf.{0} X.ringCatSheaf).map s) := by
    apply TopCat.Sheaf.isIso_iff_isIso_basis pointOpen_basis
    intro x
    change IsIso ((forget₂ (ModuleCat _) AddCommGrpCat).map (s.val.app (op (B x))))
    rw [hs]
    infer_instance
  let : Mono s := (SheafOfModules.toSheaf.{0} X.ringCatSheaf).mono_of_mono_map inferInstance
  let : Epi s := (SheafOfModules.toSheaf.{0} X.ringCatSheaf).epi_of_epi_map inferInstance
  let : IsIso s := isIso_of_mono_of_epi s
  exact ⟨(asIso s).symm⟩

end

open CategoryTheory AlgebraicGeometry PiExponentSeshadri.Geometry
variable {X Y : Scheme.{0}}

theorem finite_line_pushforward_euler (f : X ⟶ Y)
    (g : Y ⟶ Spec (CommRingCat.of ℂ)) [IsProper (f ≫ g)] [Finite X]
    (L : LineBundle X) (d : ℕ) :
    eulerCharacteristic g d ((Scheme.Modules.pushforward f).obj L.sheaf) =
      let _ : Algebra ℂ Γ(X,⊤) := (baseScalars (f ≫ g)).toAlgebra
      (Module.finrank ℂ Γ(X,⊤) : ℤ) := by
  let : DiscreteTopology X := proper_finite_discrete (f ≫ g)
  obtain ⟨e⟩ := lineBundle_trivial L
  rw [eulerCharacteristic_iso g ((Scheme.Modules.pushforward f).mapIso e) d]
  exact finite_pushforward_euler f g d

theorem finite_line_pushforward_finiteDimensional (f : X ⟶ Y)
    (g : Y ⟶ Spec (CommRingCat.of ℂ)) [IsProper (f ≫ g)] [Finite X]
    (L : LineBundle X) (n : ℕ) :
    let M := (Scheme.Modules.pushforward f).obj L.sheaf
    let _ := Module.compHom (cohomology M n) (baseScalars g)
    FiniteDimensional ℂ (cohomology M n) := by
  let : DiscreteTopology X := proper_finite_discrete (f ≫ g)
  obtain ⟨e⟩ := lineBundle_trivial L
  let M := (Scheme.Modules.pushforward f).obj L.sheaf
  let N := (Scheme.Modules.pushforward f).obj (structureSheaf X)
  let := Module.compHom (cohomology M n) (baseScalars g)
  let := Module.compHom (cohomology N n) (baseScalars g)
  let : FiniteDimensional ℂ (cohomology N n) := finite_pushforward_finiteDimensional f g n
  exact Module.Finite.of_surjective
    (cohomologyIso g ((Scheme.Modules.pushforward f).mapIso e) n).symm.toLinearMap
    (cohomologyIso g ((Scheme.Modules.pushforward f).mapIso e) n).symm.surjective

theorem finite_line_euler_eq_sum_stalks (f : X ⟶ Y)
    (g : Y ⟶ Spec (CommRingCat.of ℂ)) [IsProper (f ≫ g)] [Fintype X]
    (L : LineBundle X) (d : ℕ) :
    eulerCharacteristic g d ((Scheme.Modules.pushforward f).obj L.sheaf) =
      ∑ x : X, let _ := structuralStalkAlgebra (f ≫ g) x
        (Module.finrank ℂ (X.presheaf.stalk x) : ℤ) := by
  rw [finite_line_pushforward_euler]
  dsimp only
  have h := proper_finite_finrank_eq_sum_stalks (f ≫ g)
  dsimp only at h
  exact_mod_cast h

theorem finite_line_euler_eq_sum_stalk_lengths (f : X ⟶ Y)
    (g : Y ⟶ Spec (CommRingCat.of ℂ)) [IsProper (f ≫ g)] [Fintype X]
    (L : LineBundle X) (d : ℕ) :
    eulerCharacteristic g d ((Scheme.Modules.pushforward f).obj L.sheaf) =
      ∑ x : X, ((Module.length (X.presheaf.stalk x) (X.presheaf.stalk x)).toNat : ℤ) := by
  calc
    _ = eulerCharacteristic (f ≫ g) d (structureSheaf X) :=
      (finite_line_pushforward_euler f g L d).trans (proper_finite_euler (f ≫ g) d).symm
    _ = _ := proper_finite_euler_eq_sum_stalk_lengths (f ≫ g) d

end PiExponentSeshadri.FiniteSupport

end

end OAI
end

-- === MOD: OAI.NumberTheory.PiExponent.Ampleness.ZeroDimensionalAmple ===
section
namespace OAI

namespace PiExponent.NumericalAmpleness
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open PiExponentSeshadri.Geometry PiExponentSeshadri.Frames
variable {X : Scheme.{0}}

theorem isAmple_of_global_frame_affine [IsAffine X] (L : LineBundle X)
    (e : L.sheaf ≅ structureSheaf X) : L.IsAmple := by
  intro x V hx
  obtain ⟨r,hr,hxr⟩ := (isAffineOpen_top X).exists_basicOpen_le ⟨x,hx⟩ (by trivial)
  let E := globalPowerFrame e 1
  let s : GlobalSections X (L.pow 1).sheaf := scalarEnd r ≫ E.inv
  have he : coefficient E s = r := by
    have hcomp : (scalarEnd r ≫ E.inv) ≫ E.hom = scalarEnd r := by
      exact (Category.assoc (scalarEnd r) E.inv E.hom).trans
        ((congrArg (fun g : structureSheaf X ⟶ structureSheaf X => scalarEnd r ≫ g)
          E.inv_hom_id).trans (Category.comp_id (scalarEnd r)))
    exact (congrArg (fun f : structureSheaf X ⟶ structureSheaf X => endValue f)
      hcomp).trans (endValue_scalarEnd r)
  have hopen : sectionOpen X s = X.basicOpen r := by
    change PiExponentSeshadri.SectionOpens.isoOpen s = _
    exact (isoOpen_eq_basicOpen E s).trans (congrArg X.basicOpen he)
  exact ⟨1,by decide,s,hopen.symm ▸ hxr,hopen.le.trans hr,hopen.symm ▸ (isAffineOpen_top X).basicOpen r⟩

theorem isAmple_of_proper_dimension_zero [IsLocallyNoetherian X]
    (p : X ⟶ Spec (CommRingCat.of ℂ)) [IsProper p]
    (hdim : topologicalKrullDim X ≤ 0) (L : LineBundle X) : L.IsAmple := by
  let : IsLocallyArtinian X := IsLocallyArtinian.of_topologicalKrullDim_le_zero hdim
  let : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace p
  let : Finite X := finite_of_compact_of_discrete
  let : IsAffine X := proper_finite_scheme_isAffine p
  obtain ⟨e⟩ := PiExponentSeshadri.FiniteSupport.lineBundle_trivial L
  exact isAmple_of_global_frame_affine L e

end
end PiExponent.NumericalAmpleness

end OAI
end

-- === MOD: OAI.NumberTheory.PiExponent.Cohomology.EulerZeroDimensional ===
section
namespace OAI

namespace PiExponent.NumericalAmpleness
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open PiExponentSeshadri.Geometry
variable {X : Scheme.{0}}

theorem discreteTopology_of_dim_le_zero [IsLocallyNoetherian X]
    (hdim : topologicalKrullDim X ≤ 0) : DiscreteTopology X := by
  let : IsLocallyArtinian X := IsLocallyArtinian.of_topologicalKrullDim_le_zero hdim
  infer_instance

theorem finite_of_dim_le_zero [IsNoetherian X]
    (hdim : topologicalKrullDim X ≤ 0) : Finite X := by
  let : DiscreteTopology X := discreteTopology_of_dim_le_zero hdim
  exact finite_of_compact_of_discrete

theorem lineBundle_trivial_of_dim_le_zero [IsLocallyNoetherian X]
    (hdim : topologicalKrullDim X ≤ 0) (L : LineBundle X) :
    Nonempty (L.sheaf ≅ structureSheaf X) := by
  let : DiscreteTopology X := discreteTopology_of_dim_le_zero hdim
  exact PiExponentSeshadri.FiniteSupport.lineBundle_trivial L

theorem eulerCharacteristic_tensor_pow_eq_of_dim_le_zero [IsNoetherian X]
    (p : X ⟶ Spec (CommRingCat.of ℂ)) (L : LineBundle X) (M : X.Modules) (d : ℕ)
    (hdim : topologicalKrullDim X ≤ 0) (n : ℕ) :
    eulerCharacteristic p d (moduleTensor X M (L.pow n).sheaf) =
      eulerCharacteristic p d M := by
  obtain ⟨e⟩ := lineBundle_trivial_of_dim_le_zero hdim (L.pow n)
  exact eulerCharacteristic_iso p
    (moduleTensorIso (Iso.refl M) e ≪≫ moduleTensorRightUnit M) d

theorem eulerCharacteristic_pow_eq_of_dim_le_zero [IsNoetherian X]
    (p : X ⟶ Spec (CommRingCat.of ℂ)) (L : LineBundle X) (d : ℕ)
    (hdim : topologicalKrullDim X ≤ 0) (n : ℕ) :
    eulerCharacteristic p d (L.pow n).sheaf =
      eulerCharacteristic p d (structureSheaf X) := by
  obtain ⟨e⟩ := lineBundle_trivial_of_dim_le_zero hdim (L.pow n)
  exact eulerCharacteristic_iso p e d

theorem fwdDiff_eulerCharacteristic_tensor_pow_eq_zero [IsNoetherian X]
    (p : X ⟶ Spec (CommRingCat.of ℂ)) (L : LineBundle X) (M : X.Modules) (d : ℕ)
    (hdim : topologicalKrullDim X ≤ 0) :
    fwdDiff (1 : ℕ) (fun n =>
      eulerCharacteristic p d (moduleTensor X M (L.pow n).sheaf)) = 0 := by
  funext n
  simp only [fwdDiff, eulerCharacteristic_tensor_pow_eq_of_dim_le_zero p L M d hdim,
    sub_self, Pi.zero_apply]

theorem fwdDiff_eulerCharacteristic_pow_eq_zero [IsNoetherian X]
    (p : X ⟶ Spec (CommRingCat.of ℂ)) (L : LineBundle X) (d : ℕ)
    (hdim : topologicalKrullDim X ≤ 0) :
    fwdDiff (1 : ℕ) (fun n => eulerCharacteristic p d (L.pow n).sheaf) = 0 := by
  funext n
  simp only [fwdDiff, eulerCharacteristic_pow_eq_of_dim_le_zero p L d hdim,
    sub_self, Pi.zero_apply]

end
end PiExponent.NumericalAmpleness

end OAI
end

-- === MOD: OAI.NumberTheory.PiExponent.Geometry.LineBundleInverse ===
section
namespace OAI

namespace PiExponentSeshadri.Geometry
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
variable {X : Scheme}

public def LineBundle.inverseCover (L : LineBundle X) (x : X) : X.Opens :=
  (L.locallyRankOne x).choose

lemma LineBundle.mem_inverseCover (L : LineBundle X) (x : X) :
    x ∈ L.inverseCover x := (L.locallyRankOne x).choose_spec.1

public def LineBundle.inverseCoverFrame (L : LineBundle X) (x : X) :
    L.sheaf.restrict (L.inverseCover x).ι ≅ structureSheaf (L.inverseCover x).toScheme :=
  (L.locallyRankOne x).choose_spec.2.some

lemma LineBundle.inverseCover_covers (L : LineBundle X) :
    ⊤ ≤ ⨆ x, L.inverseCover x := by
  intro x _
  exact Opens.mem_iSup.mpr ⟨x, L.mem_inverseCover x⟩

public def LineBundle.inverseCocycle (L : LineBundle X) :
    LineBundleGluing.Cocycle L.inverseCover :=
  LineBundleFrameCocycle.ofFrames L.sheaf L.inverseCover L.inverseCoverFrame

public def LineBundle.inverse (L : LineBundle X) : LineBundle X :=
  LineBundleGluing.lineBundle L.inverseCocycle.inverse L.inverseCover_covers

public def lineTensorInverseIso (L : LineBundle X) :
    moduleTensor X L.sheaf L.inverse.sheaf ≅ structureSheaf X :=
  moduleTensorIso
    (LineBundleFrameCocycle.isoSheaf L.sheaf L.inverseCover L.inverseCoverFrame
      L.inverseCover_covers) (Iso.refl _) ≪≫
    LineBundleGluing.tensorInverseIso L.inverseCocycle L.inverseCover_covers

public def moduleTensorInverseCancelIso (M : X.Modules) (L : LineBundle X) :
    moduleTensor X (moduleTensor X M L.sheaf) L.inverse.sheaf ≅ M :=
  moduleLineTensorAssoc M L L.inverse ≪≫
    moduleTensorIso (Iso.refl M) (lineTensorInverseIso L) ≪≫ moduleTensorRightUnit M

public def LineBundle.dualSection (L : LineBundle X) (s : structureSheaf X ⟶ L.sheaf) :
    L.inverse.sheaf ⟶ structureSheaf X :=
  (moduleTensorUnit L.inverse.sheaf).inv ≫ moduleTensorMap s (𝟙 _) ≫
    (lineTensorInverseIso L).hom

end
end PiExponentSeshadri.Geometry

end OAI
end

-- === MOD: OAI.NumberTheory.PiExponent.Approximation.InverseDualRestriction ===
section
namespace OAI

namespace PiExponent.InverseFrames
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open PiExponentSeshadri.Geometry PiExponentSeshadri.Frames PiExponentSeshadri.TensorPure
variable {X : Scheme.{0}} {M N : X.Modules}

lemma dualMap_restrict (E : moduleTensor X M N ≅ O X) (s : O X ⟶ M) (U : X.Opens) :
    (Scheme.Modules.restrictFunctor U.ι).map (dualMap E s) ≫
      (Scheme.Modules.restrictUnitIso U.ι).hom =
    dualMap (restrictPairing E U) (restrictSection U.ι s) := by
  ext A n
  change Γ(N, U.ι ''ᵁ A) at n
  change (U.ι.appIso A).hom ((dualMap E s).app (U.ι ''ᵁ A) n) =
    (dualMap (restrictPairing E U) (restrictSection U.ι s)).app A n
  erw [dualMap_apply E s (U.ι ''ᵁ A) n,
    dualMap_apply (restrictPairing E U) (restrictSection U.ι s) A n]
  change (U.ι.appIso A).hom (E.hom.app (U.ι ''ᵁ A)
      (PiExponentSeshadri.TensorPure.pure M N (U.ι ''ᵁ A)
        (s.app (U.ι ''ᵁ A) (1 : Γ(X,U.ι ''ᵁ A))) n)) =
    (U.ι.appIso A).hom (E.hom.app (U.ι ''ᵁ A)
      ((moduleTensorRestrict U M N).inv.app A
        (PiExponentSeshadri.TensorPure.pure (M.restrict U.ι) (N.restrict U.ι) A
          ((restrictSection U.ι s).app A (1 : Γ(U.toScheme,A))) n)))
  erw [restrict_pure_inv U M N A
    ((restrictSection U.ι s).app A (1 : Γ(U.toScheme,A))) n]
  change (U.ι.appIso A).hom (E.hom.app (U.ι ''ᵁ A)
      (PiExponentSeshadri.TensorPure.pure M N (U.ι ''ᵁ A)
        (s.app (U.ι ''ᵁ A) (1 : Γ(X,U.ι ''ᵁ A))) n)) =
    (U.ι.appIso A).hom (E.hom.app (U.ι ''ᵁ A)
      (PiExponentSeshadri.TensorPure.pure M N (U.ι ''ᵁ A)
        (s.app (U.ι ''ᵁ A) ((U.ι.appIso A).inv (1 : Γ(U.toScheme,A)))) n))
  rw [show (U.ι.appIso A).inv (1 : Γ(U.toScheme,A)) = (1 : Γ(X,U.ι ''ᵁ A)) from
    (U.ι.appIso A).inv.hom.map_one]

lemma dualMap_restrict_coefficient (E : moduleTensor X M N ≅ O X)
    (s : O X ⟶ M) (U : X.Opens) (e : M.restrict U.ι ≅ O U.toScheme) :
    endValue ((inverseOpenFrame E U e).inv ≫
      (Scheme.Modules.restrictFunctor U.ι).map (dualMap E s) ≫
      (Scheme.Modules.restrictUnitIso U.ι).hom) =
    coefficient e (restrictSection U.ι s) := by
  erw [dualMap_restrict]
  exact dualMap_coefficient (restrictPairing E U) e (restrictSection U.ι s)

lemma dualSection_restrict_coefficient (L : LineBundle X)
    (s : structureSheaf X ⟶ L.sheaf) (U : X.Opens)
    (e : L.sheaf.restrict U.ι ≅ structureSheaf U.toScheme) :
    endValue ((inverseOpenFrame (lineTensorInverseIso L) U e).inv ≫
      (Scheme.Modules.restrictFunctor U.ι).map (L.dualSection s) ≫
      (Scheme.Modules.restrictUnitIso U.ι).hom) =
    coefficient e (restrictSection U.ι s) :=
  dualMap_restrict_coefficient (lineTensorInverseIso L) s U e

end
end PiExponent.InverseFrames

end OAI
end

-- === MOD: OAI.NumberTheory.PiExponent.Geometry.PrincipalCartierSequence ===
section
namespace OAI

namespace PiExponentSeshadri.PrincipalSequence
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open PiExponentSeshadri.Geometry PiExponentSeshadri.Frames
variable {X Y : Scheme.{0}}

lemma scalarEnd_eq_multiply (r : Γ(X,⊤)) : scalarEnd r = IdealModule.multiply r := rfl

lemma end_regular_of_mono (a : O X ⟶ O X) [Mono a] : IsLeftRegular (endValue a) := by
  have hinj : Function.Injective (a.val.app (op ⊤)) :=
    PresheafOfModules.injective_of_mono
      ((Scheme.Modules.toPresheafOfModules X).map a) (op ⊤)
  intro r s hrs
  apply hinj
  change a.app ⊤ r = a.app ⊤ s
  rw [end_apply a ⊤ r, end_apply a ⊤ s]
  change r * endValue a = s * endValue a
  simpa only [mul_comm] using hrs

theorem exact [IsAffine Y] (f : X ⟶ Y) [IsClosedImmersion f]
    (a : O Y ⟶ O Y) [Mono a]
    (h : f.ker.ideal ⟨⊤,isAffineOpen_top Y⟩ = Ideal.span {endValue a}) :
    ∃ hz : a ≫ IdealModule.structureMap f = 0,
      (ShortComplex.mk a (IdealModule.structureMap f) hz).ShortExact := by
  let r := endValue a
  have hr : f.appTop r = 0 := by
    change r ∈ RingHom.ker f.appTop.hom
    erw [← Scheme.Hom.ker_apply f ⟨⊤,isAffineOpen_top Y⟩, h]
    exact Ideal.subset_span (Set.mem_singleton r)
  have hreg : IsLeftRegular r := end_regular_of_mono a
  have hprincipal (U : Y.affineOpens) : f.ker.ideal U =
      Ideal.span {Y.presheaf.map (homOfLE (show U.1 ≤ ⊤ from le_top)).op r} := by
    rw [← f.ker.map_ideal (U := U) (V := ⟨⊤,isAffineOpen_top Y⟩) (by change U.1 ≤ ⊤; exact le_top), h]
    simp only [Ideal.map_span, Set.image_singleton]
    rfl
  have hi : IsIso (IdealModule.equationToIdeal f r hr) :=
    IdealModule.isIso_equationToIdeal f r hr hprincipal
      (IdealModule.restriction_regular r hreg)
  have he : a = IdealModule.multiply r := by
    rw [← scalarEnd_eq_multiply]
    apply endValue_injective
    simp [r]
  have hz : a ≫ IdealModule.structureMap f = 0 := by
    rw [he]
    exact IdealModule.multiply_structure_zero f r hr
  refine ⟨hz,?_⟩
  let S := ShortComplex.mk a (IdealModule.structureMap f) hz
  let T := ShortComplex.mk (IdealModule.inclusion f) (IdealModule.structureMap f)
    (kernel.condition (IdealModule.structureMap f))
  let e : S ≅ T := ShortComplex.isoMk (@asIso Y.Modules _ _ _ (IdealModule.equationToIdeal f r hr) hi)
    (Iso.refl _) (Iso.refl _) (by
      change IdealModule.equationToIdeal f r hr ≫ IdealModule.inclusion f = a ≫ 𝟙 _
      exact (IdealModule.equationToIdeal_inclusion f r hr).trans
        (he.symm.trans (Category.comp_id a).symm)) (by exact (Category.id_comp _).trans (Category.comp_id _).symm)
  have hg : Epi (IdealModule.structureMap f) := IdealModule.structureMap_epi f
  exact { exact := ShortComplex.exact_of_iso e.symm (ShortComplex.exact_kernel _), epi_g := hg }

end
end PiExponentSeshadri.PrincipalSequence

end OAI
end

-- === MOD: OAI.NumberTheory.PiExponent.Geometry.CartierSequence ===
section
namespace OAI

namespace PiExponentSeshadri.CartierSequence
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open PiExponentSeshadri.Geometry PiExponentSeshadri.Frames
variable {X : Scheme.{0}}

lemma chart_topIso_naturality {Y : Scheme.{0}} (j : Y ⟶ X) (U : X.Opens) :
    U.topIso.hom ≫ j.app U ≫ (j ⁻¹ᵁ U).topIso.inv = (j ∣_ U).appTop := by
  have H := (arrowResLEAppIso j U (j ⁻¹ᵁ U) le_rfl).hom.w
  change U.topIso.hom ≫ j.appLE U (j ⁻¹ᵁ U) le_rfl =
    (j.resLE U (j ⁻¹ᵁ U) le_rfl).appTop ≫ (j ⁻¹ᵁ U).topIso.hom at H
  rw [Scheme.Hom.resLE_eq_morphismRestrict, Scheme.Hom.appLE_eq_app] at H
  apply (cancel_mono (j ⁻¹ᵁ U).topIso.hom).mp
  simpa only [Category.assoc, Iso.inv_hom_id, Category.comp_id] using H

lemma restriction_principal (_p : X ⟶ Spec (CommRingCat.of ℂ))
    (I : X.IdealSheafData) (U : X.affineOpens) (r : Γ(U.1.toScheme,⊤))
    (hI : I.ideal U = Ideal.span {U.1.topIso.hom r}) :
    (I.subschemeι ∣_ U.1).ker.ideal ⟨⊤,isAffineOpen_top U.1.toScheme⟩ =
      Ideal.span {r} := by
  ext z
  rw [Scheme.Hom.ker_apply,RingHom.mem_ker]
  change (I.subschemeι ∣_ U.1).appTop z = 0 ↔ z ∈ Ideal.span {r}
  have hz : (I.subschemeι ∣_ U.1).appTop z = 0 ↔
      U.1.topIso.hom z ∈ I.ideal U := by
    rw [← chart_topIso_naturality]
    simp only [CommRingCat.comp_apply]
    rw [← I.ker_subschemeι_app U]
    change (I.subschemeι ⁻¹ᵁ U.1).topIso.inv
      (I.subschemeι.app U.1 (U.1.topIso.hom z)) = 0 ↔
      I.subschemeι.app U.1 (U.1.topIso.hom z) = 0
    exact map_eq_zero_iff _ (ConcreteCategory.bijective_of_isIso
      (I.subschemeι ⁻¹ᵁ U.1).topIso.inv).injective
  rw [hz,hI,Ideal.mem_span_singleton,Ideal.mem_span_singleton]
  constructor
  · rintro ⟨a,ha⟩
    refine ⟨U.1.topIso.inv a,?_⟩
    have h := congrArg U.1.topIso.inv ha
    simpa only [map_mul,U.1.topIso.hom_inv_id_apply] using h
  · rintro ⟨a,ha⟩
    refine ⟨U.1.topIso.hom a,?_⟩
    simpa only [map_mul] using congrArg U.1.topIso.hom ha

theorem exact (p : X ⟶ Spec (CommRingCat.of ℂ))
    (M N : LineBundle X) (φ : M.sheaf ⟶ N.sheaf) [Mono φ]
    (I : X.IdealSheafData)
    (heq : ∀ x : X, ∃ U : X.affineOpens, x ∈ U.1 ∧
      ∃ e : M.sheaf.restrict U.1.ι ≅ O U.1.toScheme,
      ∃ d : N.sheaf.restrict U.1.ι ≅ O U.1.toScheme,
        I.ideal U = Ideal.span {U.1.topIso.hom
          (endValue (e.inv ≫ (Scheme.Modules.restrictFunctor U.1.ι).map φ ≫ d.hom))}) :
    ∃ hz : φ ≫ LineClosedUnit.map I.subschemeι N = 0,
      (ShortComplex.mk φ (LineClosedUnit.map I.subschemeι N) hz).ShortExact := by
  have local_exact (U : X.affineOpens)
      (e : M.sheaf.restrict U.1.ι ≅ O U.1.toScheme)
      (d : N.sheaf.restrict U.1.ι ≅ O U.1.toScheme)
      (hI : I.ideal U = Ideal.span {U.1.topIso.hom
        (endValue (e.inv ≫ (Scheme.Modules.restrictFunctor U.1.ι).map φ ≫ d.hom))}) :=
    PrincipalSequence.exact (I.subschemeι ∣_ U.1)
      (e.inv ≫ (Scheme.Modules.restrictFunctor U.1.ι).map φ ≫ d.hom)
      (restriction_principal p I U _ hI)
  have hz : φ ≫ LineClosedUnit.map I.subschemeι N = 0 := by
    apply PiExponent.CoherentTwist.eq_zero_of_local
    intro x
    obtain ⟨U,hx,e,d,hI⟩ := heq x
    obtain ⟨hzero,hex⟩ := local_exact U e d hI
    refine ⟨U.1,hx,?_⟩
    apply (cancel_epi e.inv).mp
    apply (cancel_mono (LineClosedUnit.frame I.subschemeι N U.1 d).hom).mp
    rw [Functor.map_comp,comp_zero,zero_comp]
    rw [Category.assoc,Category.assoc]
    rw [← d.hom_inv_id_assoc ((Scheme.Modules.restrictFunctor U.1.ι).map
      (LineClosedUnit.map I.subschemeι N))]
    simp only [Category.assoc]
    rw [LineClosedUnit.framed_map]
    simpa only [Category.assoc] using! hzero
  refine ⟨hz,{ exact := ?_, epi_g := LineClosedUnit.epi _ _ }⟩
  apply PiExponent.CoherentTwist.exact_of_local
  intro x
  obtain ⟨U,hx,e,d,hI⟩ := heq x
  obtain ⟨hzero,hex⟩ := local_exact U e d hI
  refine ⟨U.1,hx,?_⟩
  let S := (ShortComplex.mk φ (LineClosedUnit.map I.subschemeι N) hz).map
    (Scheme.Modules.restrictFunctor U.1.ι)
  let T := ShortComplex.mk (e.inv ≫ (Scheme.Modules.restrictFunctor U.1.ι).map φ ≫ d.hom)
    (IdealModule.structureMap (I.subschemeι ∣_ U.1)) hzero
  let ee : S ≅ T := ShortComplex.isoMk e d (LineClosedUnit.frame I.subschemeι N U.1 d)
    (by dsimp [S, T]; simp only [ShortComplex.map_f, ← Category.assoc]; erw [e.hom_inv_id, Category.id_comp]; rfl) (by
      change d.hom ≫ IdealModule.structureMap (I.subschemeι ∣_ U.1) =
        (Scheme.Modules.restrictFunctor U.1.ι).map (LineClosedUnit.map I.subschemeι N) ≫ _
      rw [← LineClosedUnit.framed_map I.subschemeι N U.1 d]
      exact d.hom_inv_id_assoc _)
  exact ShortComplex.exact_of_iso ee.symm hex.exact

end
end PiExponentSeshadri.CartierSequence

end OAI
end

-- === MOD: OAI.NumberTheory.PiExponent.Cohomology.CartierEulerDifference ===
section
namespace OAI

namespace PiExponent.NumericalAmpleness

noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
open PiExponentSeshadri.Geometry PiExponentSeshadri.Frames

variable {X : Scheme.{0}}

theorem eulerCharacteristic_eq_pred_of_cohomology_zero
    (p : X ⟶ Spec (CommRingCat.of ℂ)) (M : X.Modules) (d : ℕ)
    (hzero : ∀ z : cohomology M d, z = 0) :
    eulerCharacteristic p d M = eulerCharacteristic p (d-1) M := by
  have : Subsingleton (cohomology M d) :=
    ⟨fun a b => (hzero a).trans (hzero b).symm⟩
  have hdim : cohomologyDimension p M d = 0 := by
    let := Module.compHom (cohomology M d) (baseScalars p)
    exact Module.finrank_zero_of_subsingleton
  cases d with
  | zero => rfl
  | succ d =>
    simp only [Nat.add_sub_cancel, eulerCharacteristic, Finset.sum_range_succ,
      hdim, Nat.cast_zero, mul_zero, add_zero]

theorem cartier_euler_difference
    (p : X ⟶ Spec (CommRingCat.of ℂ))
    (M N : LineBundle X) (φ : M.sheaf ⟶ N.sheaf) [Mono φ]
    (I : X.IdealSheafData)
    (heq : ∀ x : X, ∃ U : X.affineOpens, x ∈ U.1 ∧
      ∃ e : M.sheaf.restrict U.1.ι ≅ O U.1.toScheme,
      ∃ e' : N.sheaf.restrict U.1.ι ≅ O U.1.toScheme,
        I.ideal U = Ideal.span {U.1.topIso.hom
          (endValue (e.inv ≫ (Scheme.Modules.restrictFunctor U.1.ι).map φ ≫ e'.hom))})
    (d : ℕ)
    (hfiniteM : ∀ q ≤ d, letI := Module.compHom (cohomology M.sheaf q) (baseScalars p)
      FiniteDimensional ℂ (cohomology M.sheaf q))
    (hfiniteN : ∀ q ≤ d, letI := Module.compHom (cohomology N.sheaf q) (baseScalars p)
      FiniteDimensional ℂ (cohomology N.sheaf q))
    (hfiniteRestricted : ∀ q ≤ d,
      letI := Module.compHom
        (cohomology ((Scheme.Modules.pullback I.subschemeι).obj N.sheaf) q)
        (baseScalars (I.subschemeι ≫ p))
      FiniteDimensional ℂ (cohomology ((Scheme.Modules.pullback I.subschemeι).obj N.sheaf) q))
    (hzeroM : ∀ z : cohomology M.sheaf (d+1), z = 0)
    (hzeroRestricted : ∀ z : cohomology ((Scheme.Modules.pullback I.subschemeι).obj N.sheaf) d,
      z = 0) :
    eulerCharacteristic p d N.sheaf - eulerCharacteristic p d M.sheaf =
      eulerCharacteristic (I.subschemeι ≫ p) (d-1)
        ((Scheme.Modules.pullback I.subschemeι).obj N.sheaf) := by
  obtain ⟨hz,hS⟩ := PiExponentSeshadri.CartierSequence.exact p M N φ I heq
  have : Subsingleton (cohomology M.sheaf (d+1)) :=
    ⟨fun a b => (hzeroM a).trans (hzeroM b).symm⟩
  have hfinitePushforward (q : ℕ) (hq : q ≤ d) :
      letI := Module.compHom
        (cohomology ((Scheme.Modules.pushforward I.subschemeι).obj
          ((Scheme.Modules.pullback I.subschemeι).obj N.sheaf)) q) (baseScalars p)
      FiniteDimensional ℂ
        (cohomology ((Scheme.Modules.pushforward I.subschemeι).obj
          ((Scheme.Modules.pullback I.subschemeι).obj N.sheaf)) q) := by
    let := Module.compHom
      (cohomology ((Scheme.Modules.pullback I.subschemeι).obj N.sheaf) q)
      (baseScalars (I.subschemeι ≫ p))
    let := Module.compHom
      (cohomology ((Scheme.Modules.pushforward I.subschemeι).obj
        ((Scheme.Modules.pullback I.subschemeι).obj N.sheaf)) q) (baseScalars p)
    have := hfiniteRestricted q hq
    let e := ClosedImmersionSerreTransfer.cohomologyLinearEquiv I.subschemeι p
      ((Scheme.Modules.pullback I.subschemeι).obj N.sheaf) q
    exact FiniteDimensional.of_surjective e.toLinearMap e.surjective
  have hEuler := eulerCharacteristic_add p hS d hfiniteM hfiniteN hfinitePushforward
  change eulerCharacteristic p d N.sheaf = eulerCharacteristic p d M.sheaf +
    eulerCharacteristic p d ((Scheme.Modules.pushforward I.subschemeι).obj
      ((Scheme.Modules.pullback I.subschemeι).obj N.sheaf)) at hEuler
  rw [ClosedImmersionSerreTransfer.euler_pushforward,
    eulerCharacteristic_eq_pred_of_cohomology_zero (I.subschemeι ≫ p)
      ((Scheme.Modules.pullback I.subschemeι).obj N.sheaf) d hzeroRestricted] at hEuler
  exact sub_eq_iff_eq_add.mpr (by simpa only [add_comm] using hEuler)

end
end PiExponent.NumericalAmpleness

end OAI
end

-- === MOD: OAI.NumberTheory.PiExponent.Geometry.CartierDegreeLength ===
section
namespace OAI

noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace
open PiExponentSeshadri.Geometry PiExponentSeshadri.Frames

namespace PiExponent.CartierDegreeLength

theorem cartier_euler_difference_eq_sum_local_lengths
    {X : Scheme.{0}} [IsIntegral X]
    (p : X ⟶ Spec (CommRingCat.of ℂ)) [IsProper p]
    (hd : topologicalKrullDim X ≤ 1)
    (M N : LineBundle X) (φ : M.sheaf ⟶ N.sheaf) [Mono φ]
    (I : X.IdealSheafData) (hI : I ≠ ⊥)
    (heq : ∀ x : X, ∃ U : X.affineOpens, x ∈ U.1 ∧
      ∃ e : M.sheaf.restrict U.1.ι ≅ O U.1.toScheme,
      ∃ d : N.sheaf.restrict U.1.ι ≅ O U.1.toScheme,
        I.ideal U = Ideal.span {U.1.topIso.hom
          (endValue (e.inv ≫ (Scheme.Modules.restrictFunctor U.1.ι).map φ ≫ d.hom))})
    (hfiniteM : ∀ n ≤ 1, letI := Module.compHom (cohomology M.sheaf n) (baseScalars p)
      FiniteDimensional ℂ (cohomology M.sheaf n))
    (hfiniteN : ∀ n ≤ 1, letI := Module.compHom (cohomology N.sheaf n) (baseScalars p)
      FiniteDimensional ℂ (cohomology N.sheaf n))
    [Subsingleton (cohomology M.sheaf 2)] :
    letI : Finite I.subscheme := finite_subscheme_of_curve p hd I hI
    letI : Fintype I.subscheme := Fintype.ofFinite _
    eulerCharacteristic p 1 N.sheaf - eulerCharacteristic p 1 M.sheaf =
      ∑ x : I.subscheme,
        ((Module.length (I.subscheme.presheaf.stalk x)
          (I.subscheme.presheaf.stalk x)).toNat : ℤ) := by
  let : Finite I.subscheme := finite_subscheme_of_curve p hd I hI
  let : Fintype I.subscheme := Fintype.ofFinite _
  obtain ⟨hz, hseq⟩ := PiExponentSeshadri.CartierSequence.exact p M N φ I heq
  have hfiniteZ (n : ℕ) (_hn : n ≤ 1) :=
    PiExponentSeshadri.FiniteSupport.finite_line_pushforward_finiteDimensional
      I.subschemeι p (N.pullback I.subschemeι) n
  have h := eulerCharacteristic_add p hseq 1 hfiniteM hfiniteN hfiniteZ
  have hdiff : eulerCharacteristic p 1 N.sheaf - eulerCharacteristic p 1 M.sheaf =
      eulerCharacteristic p 1
        ((Scheme.Modules.pushforward I.subschemeι).obj
          ((Scheme.Modules.pullback I.subschemeι).obj N.sheaf)) := by
    exact sub_eq_iff_eq_add.mpr (by simpa [add_comm] using h)
  exact hdiff.trans
    (PiExponentSeshadri.FiniteSupport.finite_line_euler_eq_sum_stalk_lengths
      I.subschemeι p (N.pullback I.subschemeι) 1)

end PiExponent.CartierDegreeLength

end

end OAI
end

-- === MOD: OAI.NumberTheory.PiExponent.Geometry.ProjectiveCoordinateScalars ===
section
namespace OAI

noncomputable section

namespace PiExponentSeshadri.ProjectiveChartSections
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open PiExponentSeshadri.Geometry ModuleFlasque

private abbrev schemeFreeOpen_Geometry_ProjectiveCoordinateScalars (X : Scheme) (U : X.Opens) : X.Modules :=
  freeOpen X.ringCatSheaf U

variable {X : Scheme} (U : X.Opens) (M : X.Modules)
local instance instModuleCarrierObjOppositeOpensCarrierCarrierCommRingCatPresheafOpOpensTopHomSheafOfModulesRingCatSheafFreeOpen :
    Module Γ(X,⊤) (schemeFreeOpen_Geometry_ProjectiveCoordinateScalars X U ⟶ M) :=
  sheafHomModule X _ M

lemma freeOpenAddEquiv_smul (r : Γ(X,⊤)) (b : schemeFreeOpen_Geometry_ProjectiveCoordinateScalars X U ⟶ M) :
    freeOpenAddEquiv U M (r • b) = restrictScalar X U r • freeOpenAddEquiv U M b := by
  rfl

lemma framedHomCoefficientsEquiv_smul
    (e : M.restrict U.ι ≅ structureSheaf U.toScheme)
    (r : Γ(X,⊤)) (b : schemeFreeOpen_Geometry_ProjectiveCoordinateScalars X U ⟶ M) :
    framedHomCoefficientsEquiv U M e (r • b) =
      restrictScalar X U r * framedHomCoefficientsEquiv U M e b := by
  change framedCoefficientsEquiv U M e (freeOpenAddEquiv U M (r • b)) = _
  rw [freeOpenAddEquiv_smul, framedCoefficientsEquiv_smul]
  rfl
end PiExponentSeshadri.ProjectiveChartSections

namespace PiExponent.GeometrySupport.ProjectiveLaurentVertex
open PiExponent.ProjectiveMonomialCech
variable {K σ : Type} [CommRing K] [Fintype σ]

lemma groupAlgebraToLaurent_smul (i : σ) (d : ℤ) (c : K)
    (z : chartGroupAlgebra (R := K) i) :
    groupAlgebraToLaurent i d (c • z) = c • groupAlgebraToLaurent i d z := by
  ext a
  rfl

lemma overlapLaurent_constant_mul (i : σ) (d : ℤ) (a : Finset {j : σ // j ≠ i})
    (c : K) (z : Localization.Away (chartProduct (R := K) i a)) :
    overlapLaurent i d a (algebraMap (MvPolynomial {j : σ // j ≠ i} K) _ (MvPolynomial.C c) * z) =
      c • overlapLaurent i d a z := by
  change groupAlgebraToLaurent i d
    (overlapToGroupAlgebra i a (algebraMap (MvPolynomial {j : σ // j ≠ i} K) _ (MvPolynomial.C c) * z)) = _
  rw [map_mul, overlapToGroupAlgebra_base]
  have hc : polynomialToGroupAlgebra i (MvPolynomial.C c) =
      AddMonoidAlgebra.single 0 c := by
    change AddMonoidAlgebra.mapDomain _ (AddMonoidAlgebra.single 0 c) = _
    rw [AddMonoidAlgebra.mapDomain_single, map_zero]
  have hs (z' : chartGroupAlgebra (R := K) i) :
      AddMonoidAlgebra.single 0 c * z' = c • z' := by
    ext a'
    simp only [AddMonoidAlgebra.coeff_single_zero_mul, AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul]
  rw [hc, hs, groupAlgebraToLaurent_smul]
  rfl
end PiExponent.GeometrySupport.ProjectiveLaurentVertex

namespace PiExponentSeshadri.Projective
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open PiExponentSeshadri.Frames PiExponentSeshadri.Geometry ModuleFlasque ProjectiveChartSections
open PiExponent.ProjectiveMonomialCech
open PiExponent.GeometrySupport.ProjectiveLaurentVertex
open PiExponent.GeometrySupport.ProjectiveTupleCharts
noncomputable local instance inst_Geometry_ProjectiveCoordinateScalars_1 {σ R : Type*} [CommSemiring R] : GradedAlgebra (MvPolynomial.homogeneousSubmodule σ R) := MvPolynomial.gradedAlgebra
variable {X : Scheme} {K σ : Type} [CommRing K] [Fintype σ]
variable (M : X.Modules) (s : σ → (O X ⟶ M)) (k : K →+* Γ(X,⊤))
variable (hc : (⨆i,SectionOpens.isoOpen (s i))=⊤)
variable (f : X ≅ Proj (PolyGrade K σ)) (hf : sectionsMorphism k s hc=f.hom)
variable (N : X.Modules)
local instance instModuleCarrierObjOppositeOpensCarrierCarrierCommRingCatPresheafOpOpensTopHomSheafOfModulesRingCatSheafFreeOpen
    (U : X.Opens) : Module Γ(X,⊤) (schemeFreeOpen_Geometry_ProjectiveCoordinateScalars X U ⟶ N) :=
  sheafHomModule X _ N
variable (e : ∀ i, N.restrict (SectionOpens.isoOpen (s i)).ι ≅
  structureSheaf (SectionOpens.isoOpen (s i)).toScheme) (d : ℤ)

lemma coordinateFramedOverlap_smul (i : σ) (a : Finset (ChartVariables i))
    (c : K) (b : schemeFreeOpen_Geometry_ProjectiveCoordinateScalars X (coordinateFiniteOpen M s i a) ⟶ N) :
    coordinateFramedOverlap M s k hc f hf N e d i a ((k c) • b) =
      c • coordinateFramedOverlap M s k hc f hf N e d i a b := by
  let g := framedHomCoefficientsEquiv (coordinateFiniteOpen M s i a) N
    (restrictOpenFrame inf_le_left (e i))
  let r := coordinateFiniteRingEquiv M s k hc f hf i a
  change overlapLaurent i d a (r (g ((k c) • b))) = c • overlapLaurent i d a (r (g b))
  have hs : g ((k c) • b) = restrictScalar X (coordinateFiniteOpen M s i a) (k c) * g b :=
    framedHomCoefficientsEquiv_smul (coordinateFiniteOpen M s i a) N
      (restrictOpenFrame inf_le_left (e i)) (k c) b
  have hr : r (restrictScalar X (coordinateFiniteOpen M s i a) (k c)) =
      algebraMap _ _ (MvPolynomial.C c) :=
    coordinateFiniteRingEquiv_constant M s k hc f hf i a c
  rw [hs, map_mul, hr]
  exact overlapLaurent_constant_mul i d a c _

lemma coordinateFramedTuple_smul (q : ℕ) (t : Fin (q + 1) → σ)
    (c : K) (b : schemeFreeOpen_Geometry_ProjectiveCoordinateScalars X
      (PiExponent.GeometrySupport.CechHigher.intersection (fun i => SectionOpens.isoOpen (s i)) t) ⟶ N) :
    coordinateFramedTuple M s k hc f hf N e d q t ((k c) • b) =
      c • coordinateFramedTuple M s k hc f hf N e d q t b := by
  have htrans : freeOpenHomCongr N (coordinateFiniteOpen_tuple M s t 0) ((k c) • b) =
      (k c) • freeOpenHomCongr N (coordinateFiniteOpen_tuple M s t 0) b := by
    change freeOpenMap X.ringCatSheaf (eqToHom (coordinateFiniteOpen_tuple M s t 0)) ≫
      ((k c) • b) = _
    exact Linear.comp_smul (C := X.Modules) _ _ _ _ (k c) b
  change coordinateFramedOverlap M s k hc f hf N e d (t 0) (tupleVariables t 0)
    (freeOpenHomCongr N (coordinateFiniteOpen_tuple M s t 0) ((k c) • b)) = _
  rw [htrans]
  exact coordinateFramedOverlap_smul M s k hc f hf N e d _ _ c _

end PiExponentSeshadri.Projective

end

end OAI
end

-- === MOD: OAI.NumberTheory.PiExponent.Geometry.ProjectiveMonomialFinite ===
section
namespace OAI

namespace PiExponent.ProjectiveMonomialFinite
noncomputable section
noncomputable local instance inst_Geometry_ProjectiveMonomialFinite_1 (p : Prop) : Decidable p := Classical.propDecidable p
open scoped BigOperators
open ProjectiveMonomialCech ProjectiveMonomialCechHigher

variable {ι K : Type*} [Fintype ι]

public def AllNegative {d : ℤ} (a : Monomial ι d) : Prop := ∀ i, a.val i < 0

theorem allNegative_coordinate_bounds {d : ℤ} {a : Monomial ι d}
    (ha : AllNegative a) (i : ι) : d ≤ a.val i ∧ a.val i ≤ 0 := by
  classical
  refine ⟨?_, le_of_lt (ha i)⟩
  calc
    d = ∑ j, a.val j := a.property.symm
    _ ≤ a.val i := by
      have hsub : ({i} : Finset ι) ⊆ Finset.univ := by simp
      rw [← Finset.sum_sdiff hsub, Finset.sum_singleton]
      linarith [Finset.sum_nonpos (s := Finset.univ \ {i}) (f := a.val) (fun j _ => le_of_lt (ha j))]

public instance allNegative_finite (d : ℤ) : Finite {a : Monomial ι d // AllNegative a} := by
  let f : {a : Monomial ι d // AllNegative a} → (ι → Set.Icc d 0) :=
    fun a i => ⟨a.val.val i, allNegative_coordinate_bounds a.property i⟩
  exact Finite.of_injective f (by
    intro a b h
    apply Subtype.ext
    apply Subtype.ext
    funext i
    exact congrArg Subtype.val (congrFun h i))

public instance allNonnegative_finite (d : ℤ) :
    Finite {a : Monomial ι d // ∀ i, 0 ≤ a.val i} := by
  classical
  have hb (a : Monomial ι d) (ha : ∀ i, 0 ≤ a.val i) (i : ι) :
      a.val i ∈ Set.Icc 0 d := by
    refine ⟨ha i, ?_⟩
    calc
      a.val i ≤ ∑ j, a.val j := Finset.single_le_sum (fun j _ => ha j) (by simp)
      _ = d := a.property
  let f : {a : Monomial ι d // ∀ i, 0 ≤ a.val i} → (ι → Set.Icc 0 d) :=
    fun a i => ⟨a.val.val i, hb a.val a.property i⟩
  exact Finite.of_injective f (by
    intro a b h
    apply Subtype.ext
    apply Subtype.ext
    funext i
    exact congrArg Subtype.val (congrFun h i))

public instance monomial_subsingleton [Subsingleton ι] (d : ℤ) : Subsingleton (Monomial ι d) := by
  classical
  constructor
  intro a b
  apply Subtype.ext
  funext i
  have hi : (Finset.univ : Finset ι) = {i} := by
    ext j
    simp [Subsingleton.elim j i]
  have ha : a.val i = d := by simpa only [hi, Finset.sum_singleton] using a.property
  have hb : b.val i = d := by simpa only [hi, Finset.sum_singleton] using b.property
  exact ha.trans hb.symm

variable [AddCommGroup K]

public def filterCochain {d : ℤ} {q : ℕ} (p : Monomial ι d → Prop)
    (c : Cochain ι (Laurent ι K d) q) : Cochain ι (Laurent ι K d) q := by
  classical
  exact fun t => (c t).filter p

@[simp] theorem filterCochain_apply {d : ℤ} {q : ℕ} (p : Monomial ι d → Prop)
    (c : Cochain ι (Laurent ι K d) q) (t : Fin (q + 1) → ι)
    (a : Monomial ι d) : filterCochain p c t a = if p a then c t a else 0 := by
  classical
  rfl

theorem filterCochain_regular {d : ℤ} {q : ℕ} (p : Monomial ι d → Prop)
    (c : Cochain ι (Laurent ι K d) q) (hc : Regular c) :
    Regular (filterCochain p c) := by
  classical
  intro t a ha i hi
  have hn : c t a ≠ 0 := by
    intro hz
    simp [filterCochain_apply, hz] at ha
  exact hc t a hn i hi

theorem differential_filterCochain {d : ℤ} {q : ℕ}
    (p : Monomial ι d → Prop) (c : Cochain ι (Laurent ι K d) q) :
    differential (filterCochain p c) = filterCochain p (differential c) := by
  classical
  funext t
  ext a
  simp only [differential_apply, filterCochain_apply]
  by_cases h : p a
  · simp only [h, ite_true]
  · simp [differential, h]

theorem filterCochain_closed {d : ℤ} {q : ℕ} (p : Monomial ι d → Prop)
    (c : Cochain ι (Laurent ι K d) q) (hc : differential c = 0) :
    differential (filterCochain p c) = 0 := by
  rw [differential_filterCochain, hc]
  funext t
  ext a
  simp

theorem exact_of_obstruction_zero {d : ℤ} {q : ℕ}
    (c : Cochain ι (Laurent ι K d) (q + 1)) (hc : Regular c)
    (hclosed : differential c = 0)
    (hzero : ∀ t a, AllNegative a → c t a = 0) :
    ∃ b : Cochain ι (Laurent ι K d) q, Regular b ∧ differential b = c := by
  classical
  cases isEmpty_or_nonempty ι with
  | inl h =>
      refine ⟨fun t => isEmptyElim (t 0), ?_, ?_⟩
      · intro t
        exact isEmptyElim (t 0)
      · funext t
        exact isEmptyElim (t 0)
  | inr h =>
      let pivot : Monomial ι d → ι := fun a =>
        if ha : ∃ i, 0 ≤ a.val i then Classical.choose ha else Classical.choice h
      have hpivot (a : Monomial ι d) (ha : ¬ AllNegative a) : 0 ≤ a.val (pivot a) := by
        have hex : ∃ i, 0 ≤ a.val i := by
          simpa only [AllNegative, not_forall, not_lt] using ha
        simp only [pivot, dif_pos hex]
        exact Classical.choose_spec hex
      refine ⟨contraction pivot c, ?_, ?_⟩
      · intro t a ha k hk
        have hn : ¬ AllNegative a := by
          intro hb
          exact ha (hzero (Fin.cons (pivot a) t) a hb)
        obtain ⟨j, hj⟩ := hc (Fin.cons (pivot a) t) a ha k hk
        cases j using Fin.cases with
        | zero =>
            simp only [Fin.cons_zero] at hj
            rw [← hj] at hk
            exact False.elim ((not_lt_of_ge (hpivot a hn)) hk)
        | succ j => exact ⟨j, by simpa only [Fin.cons_succ] using hj⟩
      · have hid := contraction_identity pivot c
        rw [hclosed] at hid
        have hz : contraction pivot (0 : Cochain ι (Laurent ι K d) (q + 2)) = 0 := by
          funext t
          ext a
          rfl
        simpa only [hz, zero_add] using hid

theorem cocycle_eq_boundary_add_negative {d : ℤ} {q : ℕ}
    (c : Cochain ι (Laurent ι K d) (q + 1)) (hc : Regular c)
    (hclosed : differential c = 0) :
    ∃ b : Cochain ι (Laurent ι K d) q,
      Regular b ∧ c = differential b + filterCochain AllNegative c := by
  classical
  let good := filterCochain (fun a => ¬ AllNegative a) c
  have hgood : Regular good := filterCochain_regular _ c hc
  have hgoodclosed : differential good = 0 := filterCochain_closed _ c hclosed
  obtain ⟨b, hb, hdb⟩ := exact_of_obstruction_zero good hgood hgoodclosed (by
    intro t a ha
    simp [good, ha])
  refine ⟨b, hb, ?_⟩
  rw [hdb]
  funext t
  ext a
  simp only [Pi.add_apply, Finsupp.add_apply, good, filterCochain_apply]
  by_cases ha : AllNegative a <;> simp [ha]

end
end PiExponent.ProjectiveMonomialFinite

end OAI
end

-- === MOD: OAI.NumberTheory.PiExponent.Cohomology.ProjectiveMonomialCohomology ===
section
namespace OAI

namespace PiExponent.ProjectiveMonomialCohomology
noncomputable section
open scoped BigOperators
open ProjectiveMonomialCech ProjectiveMonomialCechHigher ProjectiveMonomialFinite

variable {ι K : Type*} [Fintype ι] [CommRing K]

public def differentialLinear (d : ℤ) (q : ℕ) :
    Cochain ι (Laurent ι K d) q →ₗ[K] Cochain ι (Laurent ι K d) (q + 1) where
  toFun := differential
  map_add' c e := by
    funext t
    simp only [differential, Pi.add_apply, smul_add, Finset.sum_add_distrib]
  map_smul' r c := by
    funext t
    simp only [differential, Pi.smul_apply, RingHom.id_apply, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i _
    exact smul_comm _ _ _

public def regularCochains (d : ℤ) (q : ℕ) : Submodule K (Cochain ι (Laurent ι K d) q) where
  carrier := {c | Regular c}
  zero_mem' := by intro t a h; exact (h rfl).elim
  add_mem' {c e} hc he := by
    intro t a h i hi
    by_cases hca : c t a = 0
    · apply he t a _ i hi
      simpa only [Pi.add_apply, Finsupp.add_apply, hca, zero_add] using h
    · exact hc t a hca i hi
  smul_mem' r c hc := by
    intro t a h i hi
    apply hc t a _ i hi
    intro hz
    apply h
    simp [hz]

public def cycles (d : ℤ) (q : ℕ) : Submodule K (Cochain ι (Laurent ι K d) q) :=
  regularCochains d q ⊓ (differentialLinear d q).ker

theorem degreeZero_coeff_eq {d : ℤ} (c : cycles (ι := ι) (K := K) d 0) (i j : ι) :
    c.val (fun _ => i) = c.val (fun _ => j) := by
  have hc := congrFun c.property.2 ![i, j]
  change differential c.val ![i, j] = 0 at hc
  rw [differential, Fin.sum_univ_two] at hc
  have h0 : (![i, j] ∘ (0 : Fin 2).succAbove) = (fun _ : Fin 1 => j) := by
    funext k
    fin_cases k
    rfl
  have h1 : (![i, j] ∘ (1 : Fin 2).succAbove) = (fun _ : Fin 1 => i) := by
    funext k
    fin_cases k
    rfl
  have hh : c.val (fun _ => j) - c.val (fun _ => i) = 0 := by
    simpa only [h0, h1, Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_zsmul,
      neg_one_zsmul, sub_eq_add_neg] using hc
  exact (sub_eq_zero.mp hh).symm

theorem degreeZero_nonnegative [Nontrivial ι] {d : ℤ}
    (c : cycles (ι := ι) (K := K) d 0) (t : Fin 1 → ι) (a : Monomial ι d)
    (ha : c.val t a ≠ 0) : ∀ i, 0 ≤ a.val i := by
  intro i
  by_contra hi
  have hin : a.val i < 0 := lt_of_not_ge hi
  obtain ⟨j, hj⟩ := exists_ne i
  have ht : t = (fun _ => t 0) := by
    funext k
    exact congrArg t (Fin.eq_zero k)
  have he : c.val t = c.val (fun _ => j) := by
    rw [ht]
    exact degreeZero_coeff_eq c (t 0) j
  rw [he] at ha
  obtain ⟨k, hk⟩ := c.property.1 (fun _ => j) a ha i hin
  exact hj hk

public def degreeZeroCoefficients (d : ℤ) (i : ι) :
    cycles (ι := ι) (K := K) d 0 →ₗ[K]
      ({a : Monomial ι d // ∀ j, 0 ≤ a.val j} → K) where
  toFun c a := c.val (fun _ => i) a.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem degreeZeroCoefficients_injective [Nontrivial ι] (d : ℤ) (i : ι) :
    Function.Injective (degreeZeroCoefficients (ι := ι) (K := K) d i) := by
  intro c e h
  apply Subtype.ext
  funext t
  ext a
  by_cases ha : ∀ j, 0 ≤ a.val j
  · have hc : c.val t = c.val (fun _ => i) := by
      have ht : t = (fun _ => t 0) := by
        funext k
        exact congrArg t (Fin.eq_zero k)
      rw [ht]
      exact degreeZero_coeff_eq c (t 0) i
    have he : e.val t = e.val (fun _ => i) := by
      have ht : t = (fun _ => t 0) := by
        funext k
        exact congrArg t (Fin.eq_zero k)
      rw [ht]
      exact degreeZero_coeff_eq e (t 0) i
    rw [hc, he]
    exact congrFun h ⟨a, ha⟩
  · have hc : c.val t a = 0 := by
      by_contra hh
      exact ha (degreeZero_nonnegative c t a hh)
    have he : e.val t a = 0 := by
      by_contra hh
      exact ha (degreeZero_nonnegative e t a hh)
    rw [hc, he]

public instance degreeZero_finite [IsNoetherianRing K] (d : ℤ) :
    Module.Finite K (cycles (ι := ι) (K := K) d 0) := by
  cases subsingleton_or_nontrivial ι with
  | inl h => infer_instance
  | inr h =>
      let i : ι := Classical.choice (inferInstance : Nonempty ι)
      exact Module.Finite.of_injective (degreeZeroCoefficients d i)
        (degreeZeroCoefficients_injective d i)

public def boundaryMap (d : ℤ) (q : ℕ) :
    regularCochains (ι := ι) (K := K) d q →ₗ[K] cycles (ι := ι) (K := K) d (q + 1) :=
  ((differentialLinear (ι := ι) (K := K) d q).comp (regularCochains d q).subtype).codRestrict
    (cycles d (q + 1)) (fun c =>
      ⟨differential_regular c.val c.property, differential_squared c.val⟩)

public def negativeCycles (d : ℤ) (q : ℕ) : Submodule K (cycles (ι := ι) (K := K) d (q + 1)) where
  carrier := {c | ∀ t a, ¬ AllNegative a → c.val t a = 0}
  zero_mem' := by
    intro t a ha
    rfl
  add_mem' {c e} hc he := by
    intro t a ha
    change c.val t a + e.val t a = 0
    rw [hc t a ha, he t a ha, zero_add]
  smul_mem' r c hc := by
    intro t a ha
    change r • (c.val t a) = 0
    rw [hc t a ha, smul_zero]

public def negativeCoefficients (d : ℤ) (q : ℕ) :
    negativeCycles (ι := ι) (K := K) d q →ₗ[K]
      ((Fin (q + 2) → ι) → ({a : Monomial ι d // AllNegative a} → K)) where
  toFun c t a := c.val.val t a.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem negativeCoefficients_injective (d : ℤ) (q : ℕ) :
    Function.Injective (negativeCoefficients (ι := ι) (K := K) d q) := by
  intro c e h
  apply Subtype.ext
  apply Subtype.ext
  funext t
  ext a
  by_cases ha : AllNegative a
  · exact congrFun (congrFun h t) ⟨a, ha⟩
  · rw [c.property t a ha, e.property t a ha]

public instance negativeCycles_finite [IsNoetherianRing K] (d : ℤ) (q : ℕ) :
    Module.Finite K (negativeCycles (ι := ι) (K := K) d q) :=
  Module.Finite.of_injective (negativeCoefficients d q) (negativeCoefficients_injective d q)

theorem exists_negative_representative (d : ℤ) (q : ℕ)
    (c : cycles (ι := ι) (K := K) d (q + 1)) :
    ∃ z : negativeCycles (ι := ι) (K := K) d q,
      ∃ b : regularCochains (ι := ι) (K := K) d q,
        c = boundaryMap d q b + z.val := by
  classical
  let z : cycles (ι := ι) (K := K) d (q + 1) :=
    ⟨filterCochain AllNegative c.val,
      filterCochain_regular _ c.val c.property.1,
      filterCochain_closed _ c.val c.property.2⟩
  have hz : z ∈ negativeCycles d q := by
    intro t a ha
    change filterCochain AllNegative c.val t a = 0
    simp [ha]
  obtain ⟨b, hb, heq⟩ := cocycle_eq_boundary_add_negative c.val c.property.1 c.property.2
  exact ⟨⟨z, hz⟩, ⟨b, hb⟩, Subtype.ext heq⟩

theorem finite_of_boundary_annihilating_surjective [IsNoetherianRing K] (d : ℤ) (q : ℕ)
    {V : Type*} [AddCommGroup V] [Module K V]
    (f : cycles (ι := ι) (K := K) d (q + 1) →ₗ[K] V)
    (hboundary : ∀ b, f (boundaryMap d q b) = 0)
    (hsurj : Function.Surjective f) : Module.Finite K V := by
  let g : negativeCycles (ι := ι) (K := K) d q →ₗ[K] V :=
    f.comp (negativeCycles d q).subtype
  apply Module.Finite.of_surjective g
  intro x
  obtain ⟨c, hc⟩ := hsurj x
  obtain ⟨z, b, heq⟩ := exists_negative_representative d q c
  refine ⟨z, ?_⟩
  change f z.val = x
  rw [← hc, heq, map_add, hboundary, zero_add]

end
end PiExponent.ProjectiveMonomialCohomology

end OAI
end

-- === MOD: OAI.NumberTheory.PiExponent.Cohomology.LaurentCechFinite ===
section
namespace OAI

namespace PiExponent.GeometrySupport.LaurentCechFinite
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open PiExponentSeshadri.Geometry
open ProjectiveTwistCech

variable {X : Scheme.{0}} {ι K : Type} [Fintype ι] [Field K]
  {U : ι → X.Opens} {M : X.Modules} {d : ℤ}

private abbrev schemeFreeOpen_Cohomology_LaurentCechFinite (V : X.Opens) : X.Modules :=
  PiExponentSeshadri.ModuleFlasque.freeOpen X.ringCatSheaf V

noncomputable local instance freeOpenHomAddCommGroup (V : X.Opens) (N : X.Modules) :
    AddCommGroup (PiExponentSeshadri.ModuleFlasque.freeOpen X.ringCatSheaf V ⟶ N) :=
  inferInstanceAs (AddCommGroup (schemeFreeOpen_Cohomology_LaurentCechFinite V ⟶ N))

local instance (V : X.Opens) (N : X.Modules) :
    Module Γ(X, ⊤) (PiExponentSeshadri.ModuleFlasque.freeOpen X.ringCatSheaf V ⟶ N) :=
  sheafHomModule X _ N

variable (ρ : K →+* Γ(X, ⊤)) (P : LaurentCechPresentation (K := K) U M d)
  (hlinear : ∀ q t (r : K) b,
    P.coefficient q t ((ρ r) • b) = r • P.coefficient q t b)

public def cochainMap (q : ℕ) :
    CechLinear.Cochain U ρ M q →ₗ[K] ProjectiveMonomialCohomology.regularCochains (ι := ι) (K := K) d q where
  toFun c := ⟨P.toLaurent c, fun t => P.regular q t (c t)⟩
  map_add' c e := by
    apply Subtype.ext
    funext t
    exact map_add (P.coefficient q t) (c t) (e t)
  map_smul' r c := by
    apply Subtype.ext
    funext t
    exact hlinear q t r (c t)

theorem cochainMap_injective (q : ℕ) :
    Function.Injective (cochainMap ρ P hlinear q) := by
  intro c e h
  funext t
  apply P.injective q t
  exact congrFun (congrArg Subtype.val h) t

theorem cochainMap_surjective (q : ℕ) :
    Function.Surjective (cochainMap ρ P hlinear q) := by
  intro c
  choose b hb using fun t => P.surjective q t (c.val t) (c.property t)
  exact ⟨b, Subtype.ext (funext hb)⟩

public def cochainEquiv (q : ℕ) :
    CechLinear.Cochain U ρ M q ≃ₗ[K] ProjectiveMonomialCohomology.regularCochains (ι := ι) (K := K) d q :=
  LinearEquiv.ofBijective (cochainMap ρ P hlinear q)
    ⟨cochainMap_injective ρ P hlinear q, cochainMap_surjective ρ P hlinear q⟩

public def cyclesMap (q : ℕ) :
    CechLinear.cycles U ρ M q →ₗ[K] ProjectiveMonomialCohomology.cycles (ι := ι) (K := K) d q where
  toFun c := ⟨P.toLaurent c.val, fun t => P.regular q t _, by
    change ProjectiveMonomialCechHigher.differential (P.toLaurent c.val) = 0
    have hc : CechLinear.differentialLinear U ρ M q c.val = 0 := c.property
    refine (P.toLaurent_differential c.val).symm.trans
      ((congrArg (fun c : CechLinear.Cochain U ρ M (q + 1) => P.toLaurent c) hc).trans ?_)
    funext t
    exact map_zero _⟩
  map_add' c e := by
    apply Subtype.ext
    funext t
    exact map_add (P.coefficient q t) (c.val t) (e.val t)
  map_smul' r c := by
    apply Subtype.ext
    funext t
    exact hlinear q t r (c.val t)

theorem cyclesMap_injective (q : ℕ) :
    Function.Injective (cyclesMap ρ P hlinear q) := by
  intro c e h
  apply Subtype.ext
  funext t
  apply P.injective q t
  exact congrFun (congrArg Subtype.val h) t

theorem cyclesMap_surjective (q : ℕ) :
    Function.Surjective (cyclesMap ρ P hlinear q) := by
  intro c
  choose b hb using fun t => P.surjective q t (c.val t) (c.property.1 t)
  have he : P.toLaurent b = c.val := funext hb
  have hc : CechLinear.differentialLinear U ρ M q b = 0 := by
    funext t
    apply P.injective (q + 1) t
    have h := P.toLaurent_differential b
    have hc : ProjectiveMonomialCechHigher.differential c.val = 0 := c.property.2
    rw [he, hc] at h
    exact (congrFun h t).trans (map_zero (P.coefficient (q + 1) t)).symm
  exact ⟨⟨b, hc⟩, Subtype.ext he⟩

public def cyclesEquiv (q : ℕ) :
    CechLinear.cycles U ρ M q ≃ₗ[K] ProjectiveMonomialCohomology.cycles (ι := ι) (K := K) d q :=
  LinearEquiv.ofBijective (cyclesMap ρ P hlinear q)
    ⟨cyclesMap_injective ρ P hlinear q, cyclesMap_surjective ρ P hlinear q⟩

theorem cyclesEquiv_boundary (q : ℕ) (c : CechLinear.Cochain U ρ M q) :
    cyclesEquiv ρ P hlinear (q + 1) (CechLinear.boundaryToCycles U ρ M q c) =
      ProjectiveMonomialCohomology.boundaryMap d q (cochainEquiv ρ P hlinear q c) := by
  apply Subtype.ext
  exact P.toLaurent_differential c

theorem cyclesEquiv_symm_boundary (q : ℕ) (b : ProjectiveMonomialCohomology.regularCochains (ι := ι) (K := K) d q) :
    (cyclesEquiv ρ P hlinear (q + 1)).symm (ProjectiveMonomialCohomology.boundaryMap d q b) =
      CechLinear.boundaryToCycles U ρ M q ((cochainEquiv ρ P hlinear q).symm b) := by
  apply (cyclesEquiv ρ P hlinear (q + 1)).injective
  rw [LinearEquiv.apply_symm_apply, cyclesEquiv_boundary, LinearEquiv.apply_symm_apply]

include P hlinear in

theorem degreeZero_finite : Module.Finite K (CechLinear.cycles U ρ M 0) := by
  let : Module.Finite K (ProjectiveMonomialCohomology.cycles (ι := ι) (K := K) d 0) :=
    ProjectiveMonomialCohomology.degreeZero_finite d
  exact Module.Finite.of_surjective (cyclesEquiv ρ P hlinear 0).symm.toLinearMap
    (cyclesEquiv ρ P hlinear 0).symm.surjective

include P hlinear in

theorem finite_of_comparison (q : ℕ) {V : Type*} [AddCommGroup V] [Module K V]
    (f : CechLinear.cycles U ρ M (q + 1) →ₗ[K] V)
    (hboundary : ∀ b, f (CechLinear.boundaryToCycles U ρ M q b) = 0)
    (hsurj : Function.Surjective f) : Module.Finite K V := by
  let g := f.comp (cyclesEquiv ρ P hlinear (q + 1)).symm.toLinearMap
  apply ProjectiveMonomialCohomology.finite_of_boundary_annihilating_surjective d q g
  · intro b
    change f ((cyclesEquiv ρ P hlinear (q + 1)).symm
      (ProjectiveMonomialCohomology.boundaryMap d q b)) = 0
    rw [cyclesEquiv_symm_boundary]
    exact hboundary _
  · exact hsurj.comp (cyclesEquiv ρ P hlinear (q + 1)).symm.surjective

end
end PiExponent.GeometrySupport.LaurentCechFinite

end OAI
end

-- === MOD: OAI.NumberTheory.PiExponent.Cohomology.LaurentExtFinite ===
section
namespace OAI

namespace PiExponent.GeometrySupport.ActualLaurentExtFinite
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open PiExponentSeshadri.Geometry
variable {X : Scheme.{0}} {ι K : Type} [Fintype ι] [Field K]
variable {U : ι → X.Opens} {M : X.Modules} {d : ℤ}
variable (ρ : K →+* Γ(X,⊤)) (P : ProjectiveTwistCech.LaurentCechPresentation (K := K) U M d)
private abbrev schemeFreeOpen_Cohomology_LaurentExtFinite (V : X.Opens) : X.Modules :=
  PiExponentSeshadri.ModuleFlasque.freeOpen X.ringCatSheaf V

noncomputable local instance freeOpenHomAddCommGroup (V : X.Opens) (N : X.Modules) :
    AddCommGroup (PiExponentSeshadri.ModuleFlasque.freeOpen X.ringCatSheaf V ⟶ N) :=
  inferInstanceAs (AddCommGroup (schemeFreeOpen_Cohomology_LaurentExtFinite V ⟶ N))

local instance (V : X.Opens) (N : X.Modules) :
    Module Γ(X,⊤) (PiExponentSeshadri.ModuleFlasque.freeOpen X.ringCatSheaf V ⟶ N) :=
  sheafHomModule X _ N
variable (hlinear : ∀ q t (r : K) b,
  P.coefficient q t ((ρ r) • b) = r • P.coefficient q t b)
include P hlinear

theorem actualExt_zero_finite (hcover : ⊤ ≤ ⨆ i, U i) :
    Module.Finite K (CechExtFinite.ActualExt ρ (structureSheaf X) M 0) := by
  let := LaurentCechFinite.degreeZero_finite ρ P hlinear
  let F := CechExtFinite.zeroComparison U ρ M ⊤ (fun _ => le_top) hcover
  let e := CechExtFinite.sourceIso (X := X) ρ
    (A := schemeFreeOpen_Cohomology_LaurentExtFinite ⊤) (B := structureSheaf X)
    (PiExponentSeshadri.FreeOpenUnit.freeTopIso X.ringCatSheaf) M 0
  exact Module.Finite.of_surjective (e.toLinearMap.comp F)
    (e.surjective.comp (CechExtFinite.zeroComparison_surjective U ρ M ⊤
      (fun _ => le_top) hcover))

theorem actualExt_succ_finite [IsNoetherian X] [M.IsQuasicoherent]
    (hcover : ⊤ ≤ ⨆ i, U i)
    (haffine : ∀ (q : ℕ) (t : Fin (q+1) → ι),
      IsAffineOpen (CechHigher.intersection U t)) (q : ℕ) :
    Module.Finite K (CechExtFinite.ActualExt ρ (structureSheaf X) M (q+1)) := by
  obtain ⟨F, hF, hboundary⟩ :=
    CechExtFinite.affine_exists_comparison U ρ hcover M haffine q
  exact LaurentCechFinite.finite_of_comparison ρ P hlinear q F hboundary hF

theorem actualExt_finite [IsNoetherian X] [M.IsQuasicoherent]
    (hcover : ⊤ ≤ ⨆ i, U i)
    (haffine : ∀ (q : ℕ) (t : Fin (q+1) → ι),
      IsAffineOpen (CechHigher.intersection U t)) (q : ℕ) :
    Module.Finite K (CechExtFinite.ActualExt ρ (structureSheaf X) M q) := by
  cases q with
  | zero => exact actualExt_zero_finite ρ P hlinear hcover
  | succ q => exact actualExt_succ_finite ρ P hlinear hcover haffine q

theorem cohomology_finite [IsNoetherian X] [M.IsQuasicoherent]
    (hcover : ⊤ ≤ ⨆ i, U i)
    (haffine : ∀ (q : ℕ) (t : Fin (q+1) → ι),
      IsAffineOpen (CechHigher.intersection U t)) (q : ℕ) :
    letI := Module.compHom (cohomology M q) ρ
    Module.Finite K (cohomology M q) := by
  exact actualExt_finite ρ P hlinear hcover haffine q

end
end PiExponent.GeometrySupport.ActualLaurentExtFinite

end OAI
end

-- === MOD: OAI.NumberTheory.PiExponent.Geometry.ProjectiveNegativeFrames ===
section
namespace OAI

namespace PiExponentSeshadri.Projective
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open PiExponentSeshadri.Frames PiExponentSeshadri.Geometry ModuleFlasque ProjectiveChartSections
open PiExponent.InverseFrames
variable {X : Scheme} {M N : X.Modules}

public def negativeCoordinateFrame (n : ℕ)
    (E : moduleTensor X (modulePow X M n) N ≅ O X) (si : O X ⟶ M) :
    N.restrict (SectionOpens.isoOpen si).ι ≅ O (SectionOpens.isoOpen si).toScheme :=
  inverseOpenFrame E _ (coordinatePowerFrame si n)

lemma negativeCoordinateFrame_frameChange (n : ℕ)
    (E : moduleTensor X (modulePow X M n) N ≅ O X) (si sj : O X ⟶ M)
    {W : X.Opens} (hi : W ≤ SectionOpens.isoOpen si) (hj : W ≤ SectionOpens.isoOpen sj) :
    W.topIso.hom
      (frameChange (restrictOpenFrame hi (negativeCoordinateFrame n E si))
        (restrictOpenFrame hj (negativeCoordinateFrame n E sj)) : Γ(W.toScheme,⊤)) =
      coordinateRatioOn si sj hi ^ n := by
  have h := (congrArg₂
    (fun e f : N.restrict W.ι ≅ O W.toScheme => frameChange e f)
    (inverseOpenFrame_restrict E hi (coordinatePowerFrame si n))
    (inverseOpenFrame_restrict E hj (coordinatePowerFrame sj n))).trans
      (inverseOpenFrame_frameChange E W _ _)
  have hv := congrArg
    (fun z : Γ(W.toScheme,⊤)ˣ => W.topIso.hom (z : Γ(W.toScheme,⊤))) h
  refine hv.trans ?_
  erw [coordinatePowerFrame_frameChange, map_pow, topIso_hom_restrict]
  rfl

lemma negativeCoordinateFrame_hom_change_restrict (n : ℕ)
    (E : moduleTensor X (modulePow X M n) N ≅ O X) (si sj : O X ⟶ M)
    {U W : X.Opens} (hi : U ≤ SectionOpens.isoOpen si)
    (hj : W ≤ SectionOpens.isoOpen sj) (h : W ≤ U)
    (b : freeOpen X.ringCatSheaf U ⟶ N) :
    framedHomCoefficientsEquiv W N (restrictOpenFrame hj (negativeCoordinateFrame n E sj))
      (freeOpenMap X.ringCatSheaf (homOfLE h) ≫ b) =
      coordinateRatioOn si sj (h.trans hi) ^ n * X.presheaf.map (homOfLE h).op
        (framedHomCoefficientsEquiv U N (restrictOpenFrame hi (negativeCoordinateFrame n E si)) b) := by
  erw [framedHomCoefficientsEquiv_change W N
    (restrictOpenFrame (h.trans hi) (negativeCoordinateFrame n E si)),
    negativeCoordinateFrame_frameChange]
  congr 1
  have hr := framedHomCoefficientsEquiv_restrict N h
    (restrictOpenFrame hi (negativeCoordinateFrame n E si)) b
  rw [restrictOpenFrame_trans] at hr
  exact hr

end
end PiExponentSeshadri.Projective

end OAI
end

-- === MOD: OAI.NumberTheory.PiExponent.Geometry.ProjectiveNegativeTransitions ===
section
namespace OAI

namespace PiExponentSeshadri.Projective
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open PiExponentSeshadri.Frames
open PiExponent.GeometrySupport.ProjectiveLaurentVertex
open PiExponent.GeometrySupport.ProjectiveLaurentTransitions
noncomputable local instance inst_Geometry_ProjectiveNegativeTransitions_1 {σ R : Type*} [CommSemiring R] : GradedAlgebra (MvPolynomial.homogeneousSubmodule σ R) := MvPolynomial.gradedAlgebra
variable {X : Scheme} {K σ : Type} [CommRing K] [Fintype σ]
variable (M : X.Modules) (s : σ → (O X ⟶ M)) (k : K →+* Γ(X,⊤))
variable (hc : (⨆i,SectionOpens.isoOpen (s i))=⊤)
variable (f : X ≅ Proj (PolyGrade K σ)) (hf : sectionsMorphism k s hc=f.hom)

lemma coordinateFiniteRingEquiv_cross_ratio_full (i j : σ)
    (b : Finset (ChartVariables j))
    (hi : coordinateFiniteOpen M s j b ≤ SectionOpens.isoOpen (s i)) (l : σ) :
    overlapToFull j b (coordinateFiniteRingEquiv M s k hc f hf j b
      (coordinateRatioOn (s i) (s l) hi)) =
      AddMonoidAlgebra.single (standardExponent l 1 - standardExponent i 1) 1 := by
  let r := coordinateFiniteRingEquiv M s k hc f hf j b
  let hj : coordinateFiniteOpen M s j b ≤ SectionOpens.isoOpen (s j) := inf_le_left
  have hinv : r (coordinateRatioOn (s j) (s i) hj) *
      r (coordinateRatioOn (s i) (s j) hi) = 1 := by
    rw [← map_mul, coordinateRatioOn_reciprocal, map_one]
  calc
    _ = overlapToFull j b
        (r (coordinateRatioOn (s j) (s l) hj) * r (coordinateRatioOn (s i) (s j) hi)) := by
      rw [coordinateRatioOn_change (s j) (s i) (s l) hj hi, map_mul, mul_comm]
    _ = _ := overlapToFull_ratio i j l b _ _ _
      (coordinateFiniteRingEquiv_ratio_full M s k hc f hf j b l)
      (coordinateFiniteRingEquiv_ratio_full M s k hc f hf j b i) hinv

lemma coordinateNegativeFrameFactor_full (n : ℕ) (i j : σ)
    (b : Finset (ChartVariables j))
    (hi : coordinateFiniteOpen M s j b ≤ SectionOpens.isoOpen (s i)) :
    overlapToFull j b
      ((coordinateFiniteRingEquiv M s k hc f hf j b
        (coordinateRatioOn (s i) (s j) hi)) ^ n) =
      AddMonoidAlgebra.single
        (standardExponent i (-(n : ℤ)) - standardExponent j (-(n : ℤ))) 1 := by
  classical
  rw [map_pow, coordinateFiniteRingEquiv_cross_ratio_full,
    AddMonoidAlgebra.single_pow, one_pow]
  congr 1
  funext a
  simp only [Pi.smul_apply, Pi.sub_apply, standardExponent]
  split_ifs <;> simp

lemma coordinateNegativeLaurent_change (n : ℕ) (i j : σ)
    (a : Finset (ChartVariables i)) (b : Finset (ChartVariables j))
    (h : coordinateFiniteOpen M s j b ≤ coordinateFiniteOpen M s i a)
    (z : Localization.Away (chartProduct (R := K) i a)) :
    overlapLaurent j (-(n : ℤ)) b
      ((coordinateFiniteRingEquiv M s k hc f hf j b
        (coordinateRatioOn (s i) (s j) (h.trans inf_le_left))) ^ n *
        coordinateFiniteTransition M s k hc f hf i j a b h z) =
      overlapLaurent i (-(n : ℤ)) a z :=
  overlapLaurent_change_pivot i j (-(n : ℤ)) a b
    (coordinateFiniteTransition M s k hc f hf i j a b h)
    (coordinateFiniteTransition_full M s k hc f hf i j a b h) _
    (coordinateNegativeFrameFactor_full M s k hc f hf n i j b (h.trans inf_le_left)) z

end
end PiExponentSeshadri.Projective

end OAI
end

-- === MOD: OAI.NumberTheory.PiExponent.Geometry.ProjectiveNegativeCoordinates ===
section
namespace OAI

namespace PiExponentSeshadri.Projective
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open PiExponentSeshadri.Frames PiExponentSeshadri.Geometry ModuleFlasque ProjectiveChartSections
open PiExponent.ProjectiveMonomialCech
open PiExponent.GeometrySupport.ProjectiveLaurentVertex
open PiExponent.GeometrySupport.ProjectiveCoordinateAcyclicity
noncomputable local instance inst_Geometry_ProjectiveNegativeCoordinates_1 {σ R : Type*} [CommSemiring R] : GradedAlgebra (MvPolynomial.homogeneousSubmodule σ R) := MvPolynomial.gradedAlgebra
variable {X : Scheme} {K σ : Type} [CommRing K] [Fintype σ]
variable (M : X.Modules) (s : σ → (O X ⟶ M)) (k : K →+* Γ(X,⊤))
variable (hc : (⨆i,SectionOpens.isoOpen (s i))=⊤)
variable (f : X ≅ Proj (PolyGrade K σ)) (hf : sectionsMorphism k s hc=f.hom)
variable (n : ℕ) (N : X.Modules) (E : moduleTensor X (modulePow X M n) N ≅ O X)

lemma negativeCoordinateOverlap_restrict (i j : σ)
    (a : Finset (ChartVariables i)) (b : Finset (ChartVariables j))
    (h : coordinateFiniteOpen M s j b ≤ coordinateFiniteOpen M s i a)
    (z : freeOpen X.ringCatSheaf (coordinateFiniteOpen M s i a) ⟶ N) :
    coordinateFramedOverlap M s k hc f hf N (fun i => negativeCoordinateFrame n E (s i))
      (-(n : ℤ)) j b (freeOpenMap X.ringCatSheaf (homOfLE h) ≫ z) =
    coordinateFramedOverlap M s k hc f hf N (fun i => negativeCoordinateFrame n E (s i))
      (-(n : ℤ)) i a z := by
  let ci := framedHomCoefficientsEquiv (coordinateFiniteOpen M s i a) N
    (restrictOpenFrame inf_le_left (negativeCoordinateFrame n E (s i))) z
  let ri := coordinateFiniteRingEquiv M s k hc f hf i a
  let rj := coordinateFiniteRingEquiv M s k hc f hf j b
  let u := coordinateRatioOn (s i) (s j) (h.trans inf_le_left)
  have ht : coordinateFiniteTransition M s k hc f hf i j a b h (ri ci) =
      rj (X.presheaf.map (homOfLE h).op ci) := by
    simp only [coordinateFiniteTransition, RingHom.comp_apply,
      RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, ri, RingEquiv.symm_apply_apply, rj]
  dsimp only [coordinateFramedOverlap, framedLaurentOverlap, framedHomRingEquiv]
  dsimp only [AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom,
    AddEquiv.trans_apply, RingEquiv.coe_toAddEquiv]
  change overlapLaurent j (-(n : ℤ)) b
    (rj (framedHomCoefficientsEquiv (coordinateFiniteOpen M s j b) N
      (restrictOpenFrame inf_le_left (negativeCoordinateFrame n E (s j)))
      (freeOpenMap X.ringCatSheaf (homOfLE h) ≫ z))) =
    overlapLaurent i (-(n : ℤ)) a (ri ci)
  have hcoef : framedHomCoefficientsEquiv (coordinateFiniteOpen M s j b) N
      (restrictOpenFrame inf_le_left (negativeCoordinateFrame n E (s j)))
      (freeOpenMap X.ringCatSheaf (homOfLE h) ≫ z) =
      u ^ n * X.presheaf.map (homOfLE h).op ci :=
    negativeCoordinateFrame_hom_change_restrict n E (s i) (s j)
      (U := coordinateFiniteOpen M s i a) (W := coordinateFiniteOpen M s j b)
      inf_le_left inf_le_left h z
  rw [hcoef, map_mul, map_pow]
  change overlapLaurent j (-(n : ℤ)) b
    ((rj u) ^ n * rj (X.presheaf.map (homOfLE h).op ci)) = _
  rw [← ht]
  exact coordinateNegativeLaurent_change M s k hc f hf n i j a b h (ri ci)

public def negativeCoordinateLaurentPresentation :
    PiExponent.ProjectiveTwistCech.LaurentCechPresentation (K := K)
      (fun i => SectionOpens.isoOpen (s i)) N (-(n : ℤ)) :=
  coordinateFramedLaurentPresentation M s k hc f hf N
    (fun i => negativeCoordinateFrame n E (s i)) (-(n : ℤ))
    (negativeCoordinateOverlap_restrict M s k hc f hf n N E)

public def coordinateInversePowerLaurentPresentation :
    PiExponent.ProjectiveTwistCech.LaurentCechPresentation (K := K)
      (fun i => SectionOpens.isoOpen (s i))
      (((coordinateLineBundle M s hc).pow n).inverse.sheaf) (-(n : ℤ)) :=
  negativeCoordinateLaurentPresentation M s k hc f hf n _
    (lineTensorInverseIso ((coordinateLineBundle M s hc).pow n))

end
end PiExponentSeshadri.Projective

end OAI
end

-- === MOD: OAI.NumberTheory.PiExponent.Geometry.ProjectiveNegativeScalars ===
section
namespace OAI

namespace PiExponentSeshadri.Projective
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open PiExponentSeshadri.Frames PiExponentSeshadri.Geometry ModuleFlasque
open PiExponent.GeometrySupport.ProjectiveCoordinateAcyclicity
noncomputable local instance inst_Geometry_ProjectiveNegativeScalars_1 {σ R : Type*} [CommSemiring R] : GradedAlgebra (MvPolynomial.homogeneousSubmodule σ R) := MvPolynomial.gradedAlgebra
private abbrev schemeFreeOpen_Geometry_ProjectiveNegativeScalars (X : Scheme) (U : X.Opens) : X.Modules :=
  freeOpen X.ringCatSheaf U

variable {X : Scheme} {K σ : Type} [CommRing K] [Fintype σ]
variable (M : X.Modules) (s : σ → (O X ⟶ M)) (k : K →+* Γ(X,⊤))
variable (hc : (⨆i,SectionOpens.isoOpen (s i))=⊤)
variable (f : X ≅ Proj (PolyGrade K σ)) (hf : sectionsMorphism k s hc=f.hom)
variable (n : ℕ) (N : X.Modules) (E : moduleTensor X (modulePow X M n) N ≅ O X)
local instance instModuleCarrierObjOppositeOpensCarrierCarrierCommRingCatPresheafOpOpensTopHomSheafOfModulesRingCatSheafFreeOpen_1
    (U : X.Opens) (P : X.Modules) :
    Module Γ(X,⊤) (schemeFreeOpen_Geometry_ProjectiveNegativeScalars X U ⟶ P) := sheafHomModule X _ P

set_option maxRecDepth 4000 in
lemma negativeCoordinateLaurentPresentation_smul (q : ℕ) (t : Fin (q + 1) → σ)
    (c : K) (b : schemeFreeOpen_Geometry_ProjectiveNegativeScalars X
      (PiExponent.GeometrySupport.CechHigher.intersection (fun i => SectionOpens.isoOpen (s i)) t) ⟶ N) :
    (negativeCoordinateLaurentPresentation M s k hc f hf n N E).coefficient q t ((k c) • b) =
      c • (negativeCoordinateLaurentPresentation M s k hc f hf n N E).coefficient q t b :=
  coordinateFramedTuple_smul M s k hc f hf N (fun i => negativeCoordinateFrame n E (s i))
    (-(n : ℤ)) q t c b

lemma coordinateInversePowerLaurentPresentation_smul (q : ℕ) (t : Fin (q + 1) → σ)
    (c : K) (b : schemeFreeOpen_Geometry_ProjectiveNegativeScalars X
      (PiExponent.GeometrySupport.CechHigher.intersection (fun i => SectionOpens.isoOpen (s i)) t) ⟶
        ((coordinateLineBundle M s hc).pow n).inverse.sheaf) :
    (coordinateInversePowerLaurentPresentation M s k hc f hf n).coefficient q t ((k c) • b) =
      c • (coordinateInversePowerLaurentPresentation M s k hc f hf n).coefficient q t b :=
  negativeCoordinateLaurentPresentation_smul M s k hc f hf n _
    (lineTensorInverseIso ((coordinateLineBundle M s hc).pow n)) q t c b

lemma coordinateLaurentCechPresentation_smul (q : ℕ) (t : Fin (q + 1) → σ)
    (c : K) (b : schemeFreeOpen_Geometry_ProjectiveNegativeScalars X
      (PiExponent.GeometrySupport.CechHigher.intersection (fun i => SectionOpens.isoOpen (s i)) t) ⟶
        modulePow X M n) :
    (coordinateLaurentCechPresentation M s k hc f hf n).coefficient q t ((k c) • b) =
      c • (coordinateLaurentCechPresentation M s k hc f hf n).coefficient q t b := by
  have h :
      coordinateFramedTuple M s k hc f hf (modulePow X M n)
        (fun i => coordinatePowerFrame (s i) n) n q t ((k c) • b) =
      c • coordinateFramedTuple M s k hc f hf (modulePow X M n)
        (fun i => coordinatePowerFrame (s i) n) n q t b := by
    simpa only using! coordinateFramedTuple_smul M s k hc f hf (modulePow X M n)
      (fun i => coordinatePowerFrame (s i) n) n q t c b
  erw [coordinateFramedTuple, coordinateFramedOverlap] at h
  simpa only [coordinateLaurentCechPresentation,
    PiExponent.GeometrySupport.ProjectiveTupleCharts.coordinateTupleCoefficient,
    coordinatePowerOverlap] using! h

end
end PiExponentSeshadri.Projective

end OAI
end

-- === MOD: OAI.NumberTheory.PiExponent.Jets.AuxiliaryJetMap ===
section
namespace OAI

open scoped BigOperators
open Filter Topology

namespace PiExponent

public noncomputable def literalJetSubstitution {m : ℕ} (r : Fin m → ℂ)
    (G : Fin m → Polynomial ℂ) (j : ℕ) :
    PiExponentApprox.FramePolynomial m →ₐ[ℂ] MvPolynomial (Fin m) (Polynomial ℂ) :=
  MvPolynomial.aeval (Fin.cases (MvPolynomial.C (1 + Polynomial.X))
    (fun i => MvPolynomial.C (Polynomial.C ((j : ℂ) * r i) + G i) + MvPolynomial.X i))

public noncomputable def literalJetEvaluation {m : ℕ} (K : ℕ)
    (V : Fin (m + 1) → ℝ) (H : ℝ) (r : Fin m → ℂ)
    (G : Fin m → Polynomial ℂ) :
    PiExponentApprox.FramePolynomial m →ₗ[ℂ]
      ((Fin K × ↥(strictWeightedSimplex V H)) → ℂ) :=
  LinearMap.pi (fun ρ => (Polynomial.lcoeff ℂ (ρ.2.val 0)).comp
    (((MvPolynomial.lcoeff (Polynomial ℂ)
      (InterpolationMatrix.exponentVector (fun i => ρ.2.val i.succ))).restrictScalars ℂ).comp
        (literalJetSubstitution r G ρ.1.val).toLinearMap))

@[simp] theorem literalJetEvaluation_apply {m : ℕ} (K : ℕ)
    (V : Fin (m + 1) → ℝ) (H : ℝ) (r : Fin m → ℂ)
    (G : Fin m → Polynomial ℂ) (p : PiExponentApprox.FramePolynomial m)
    (ρ : Fin K × ↥(strictWeightedSimplex V H)) :
    literalJetEvaluation K V H r G p ρ =
      ((literalJetSubstitution r G ρ.1.val p).coeff
        (InterpolationMatrix.exponentVector (fun i => ρ.2.val i.succ))).coeff (ρ.2.val 0) := rfl

theorem literalJetSubstitution_monomial {m : ℕ} (r : Fin m → ℂ)
    (G : Fin m → Polynomial ℂ) (j : ℕ) (e : Fin (m + 1) → ℕ) (z : ℂ) :
    literalJetSubstitution r G j
      (MvPolynomial.monomial (InterpolationMatrix.exponentVector e) z) =
      MvPolynomial.C (Polynomial.C z) *
        InterpolationMatrix.monomialImage r G j (e 0) (fun i => e i.succ) := by
  classical
  rw [literalJetSubstitution, MvPolynomial.aeval_monomial,
    Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_succ]
  simp only [InterpolationMatrix.exponentVector_apply, Fin.cases_zero, Fin.cases_succ,
    InterpolationMatrix.monomialImage, ← map_pow]
  rfl

theorem literalJetSubstitution_polynomialOfCoefficients {m : ℕ}
    (S : Finset (Fin (m + 1) → ℕ)) (x : S → ℂ)
    (r : Fin m → ℂ) (G : Fin m → Polynomial ℂ) (j : ℕ) :
    literalJetSubstitution r G j (polynomialOfCoefficients S x) =
      InterpolationMatrix.sectionImage r G (fun c : S => c.val 0)
        (fun c i => c.val i.succ) x j := by
  classical
  change literalJetSubstitution r G j
    (∑ exponent : S, MvPolynomial.monomial
      (InterpolationMatrix.exponentVector exponent.val) (x exponent)) = _
  simp only [map_sum, literalJetSubstitution_monomial, InterpolationMatrix.sectionImage]

theorem eventually_exists_literalJet_auxiliaryPolynomial {m : ℕ}
    (W V : Fin (m + 1) → ℚ) (hW : ∀ i, 0 < W i) (hV : ∀ i, 0 < V i)
    (K : ℕ) {a : ℝ} (ha : 0 < a)
    (hvol : (K : ℝ) * a ^ (m + 1) * (∏ i, (W i : ℝ)) / (∏ i, (V i : ℝ)) < 1)
    (r : Fin m → ℂ) (G : Fin m → Polynomial ℂ) :
    ∀ᶠ N : ℝ in atTop, ∃ p : PiExponentApprox.FramePolynomial m, p ≠ 0 ∧
      PiExponentApprox.HasWeightedDegreeLE (fun i => (W i : ℝ)) N p ∧
      ∀ ρ : Fin K × ↥(strictWeightedSimplex (fun i => (V i : ℝ)) (a * N)),
        ((literalJetSubstitution r G ρ.1.val p).coeff
          (InterpolationMatrix.exponentVector (fun i => ρ.2.val i.succ))).coeff (ρ.2.val 0) = 0 := by
  filter_upwards [eventually_exists_auxiliaryPolynomial W V hW hV K ha hvol] with N hN
  obtain ⟨p, hp, hw, he⟩ := hN (literalJetEvaluation K (fun i => (V i : ℝ)) (a * N) r G)
  refine ⟨p, hp, hw, ?_⟩
  intro ρ
  have h := congrFun he ρ
  simpa only [literalJetEvaluation_apply, Pi.zero_apply] using h

end PiExponent

end OAI
end

-- === MOD: OAI.NumberTheory.PiExponent.Jets.JetPowerIdealCoprime ===
section
namespace OAI

noncomputable section
namespace PiExponent.JetPowerIdealCoprime
open MvPolynomial CompactJetPolynomial

variable {k : Type*} [Field k] {m : ℕ}

theorem pointIdeal_injective {σ : Type*} :
    Function.Injective (WeightedBezout.pointIdeal (k := k) (σ := σ)) := by
  intro a b hab
  funext i
  have hx : X i - C (a i) ∈ WeightedBezout.pointIdeal b := by
    rw [← hab]
    simp
  have hzero := (WeightedBezout.mem_pointIdeal b _).mp hx
  have hz : b i - a i = 0 := by simpa using hzero
  exact (sub_eq_zero.mp hz).symm

theorem center_pointIdeal_injective :
    Function.Injective (fun c : Fin m → k => WeightedBezout.pointIdeal (center c)) := by
  intro a b hab
  have h := pointIdeal_injective hab
  funext i
  exact congrFun h i.succ

theorem powerIdeal_pairwise_isCoprime {J : Type*}
    (c : J → Fin m → k) (hc : Function.Injective c)
    (G : Fin m → Polynomial k) (hG : ∀ i, (G i).eval 0 = 0)
    (e : Fin (m+1) → ℕ) (he : ∀ i, 0 < e i) :
    Pairwise (fun i j => IsCoprime (powerIdeal (c i) G e) (powerIdeal (c j) G e)) := by
  intro i j hij
  have hp : IsCoprime (WeightedBezout.pointIdeal (center (c i)))
      (WeightedBezout.pointIdeal (center (c j))) := by
    apply Ideal.isCoprime_of_isMaximal
    intro heq
    exact hij (hc (center_pointIdeal_injective heq))
  apply Ideal.isCoprime_iff_sup_eq.mpr
  apply Ideal.radical_eq_top.mp
  rw [Ideal.radical_sup, radical_powerIdeal (c i) G hG e he,
    radical_powerIdeal (c j) G hG e he, hp.sup_eq, Ideal.radical_top]

theorem powerIdeal_pow_pairwise_isCoprime {J : Type*}
    (c : J → Fin m → k) (hc : Function.Injective c)
    (G : Fin m → Polynomial k) (hG : ∀ i, (G i).eval 0 = 0)
    (e : Fin (m+1) → ℕ) (he : ∀ i, 0 < e i) (n : ℕ) :
    Pairwise (fun i j => IsCoprime (powerIdeal (c i) G e ^ n) (powerIdeal (c j) G e ^ n)) := by
  intro i j hij
  exact (powerIdeal_pairwise_isCoprime c hc G hG e he hij).pow

end PiExponent.JetPowerIdealCoprime

end

end OAI
end

-- === MOD: OAI.NumberTheory.PiExponent.Jets.AffineJetPackets ===
section
namespace OAI

noncomputable section
namespace PiExponent.AffineJetPackets
open CompactJetPolynomial
open scoped BigOperators

variable {m : ℕ}

theorem formalJet_packet_eq_of_sub_mem_pow
    (c : Fin m → ℂ) (T : Fin m → ℕ) (e : Fin (m+1) → ℕ)
    (v : Fin (m+1) → ℚ) (hv : ∀ i, 0 ≤ v i)
    (hT : ∀ i, v i.succ ≤ (T i : ℚ) * v 0)
    (R : ℚ) (he : ∀ i, R ≤ (e i : ℚ) * v i) (n : ℕ)
    (P Q : PiExponentApprox.FramePolynomial m)
    (hPQ : P - Q ∈ powerIdeal c (logPolynomials T) e ^ n) :
    JetGeometry.rationalCoefficientPacket v (n * R) (FormalLogJet.formalJet c P) =
      JetGeometry.rationalCoefficientPacket v (n * R) (FormalLogJet.formalJet c Q) := by
  apply (FormalLogTruncation.rationalCoefficientPacket_eq_iff v hv (n * R) _ _).mpr
  simpa only [map_sub] using formalJet_mem_weighted_of_mem_pow c T e v hv hT R he n
    (P - Q) hPQ

theorem formalJet_packets_surjective {J : Type*} [Fintype J]
    (c : J → Fin m → ℂ) (hc : Function.Injective c)
    (T : Fin m → ℕ) (e : Fin (m+1) → ℕ) (hepos : ∀ i, 0 < e i)
    (v : Fin (m+1) → ℚ) (hv : ∀ i, 0 < v i)
    (hT : ∀ i, v i.succ ≤ (T i : ℚ) * v 0)
    (R : ℚ) (he : ∀ i, R ≤ (e i : ℚ) * v i) (n : ℕ) :
    Function.Surjective (fun P : PiExponentApprox.FramePolynomial m => fun j =>
      JetGeometry.rationalCoefficientPacket v (n * R) (FormalLogJet.formalJet (c j) P)) := by
  classical
  intro packets
  choose P hP using fun j => AlgebraicJetPackets.formalJet_packet_surjective (c j)
    v hv (n * R) (packets j)
  have hcop := JetPowerIdealCoprime.powerIdeal_pow_pairwise_isCoprime c hc
    (logPolynomials T) (logPolynomials_eval_zero T) e hepos n
  obtain ⟨Q, hQ⟩ := Ideal.exists_forall_sub_mem_ideal hcop P
  refine ⟨Q, ?_⟩
  funext j
  exact (formalJet_packet_eq_of_sub_mem_pow (c j) T e v (fun i => (hv i).le)
    hT R he n Q (P j) (hQ j)).trans (hP j)

theorem packets_surjective_of_polynomialIdeal_quotient {α J : Type*} [Fintype J]
    (c : J → Fin m → ℂ) (hc : Function.Injective c)
    (T : Fin m → ℕ) (e : Fin (m+1) → ℕ) (hepos : ∀ i, 0 < e i)
    (v : Fin (m+1) → ℚ) (hv : ∀ i, 0 < v i)
    (hT : ∀ i, v i.succ ≤ (T i : ℚ) * v 0)
    (R : ℚ) (he : ∀ i, R ≤ (e i : ℚ) * v i) (n : ℕ)
    (f : α → PiExponentApprox.FramePolynomial m)
    (hf : Function.Surjective (fun a =>
      Ideal.Quotient.mk (CompactLogJetIdeal.polynomialIdeal c T e ^ n) (f a))) :
    Function.Surjective (fun a j =>
      JetGeometry.rationalCoefficientPacket v (n * R) (FormalLogJet.formalJet (c j) (f a))) := by
  intro packets
  obtain ⟨P, hP⟩ := formalJet_packets_surjective c hc T e hepos v hv hT R he n packets
  obtain ⟨a, ha⟩ := hf (Ideal.Quotient.mk _ P)
  have hdiff : f a - P ∈ CompactLogJetIdeal.polynomialIdeal c T e ^ n :=
    Ideal.Quotient.eq.mp ha
  refine ⟨a, ?_⟩
  funext j
  exact (formalJet_packet_eq_of_sub_mem_pow (c j) T e v (fun i => (hv i).le)
    hT R he n (f a) P (CompactLogJetIdeal.polynomialIdeal_pow_le c T e n j hdiff)).trans
      (congrFun hP j)

end PiExponent.AffineJetPackets

end

end OAI
end

-- === MOD: OAI.NumberTheory.PiExponent.Jets.AffineJetFramedPackets ===
section
namespace OAI

noncomputable section
namespace PiExponent.AffineJetFramedPackets
open AlgebraicGeometry CategoryTheory
open PiExponentSeshadri.Geometry PiExponentSeshadri.IdealPullback
open PiExponent.AffineJetCoefficientInterface PiExponent.BlowupJetSurjectivity
variable {X : Scheme} {m : ℕ} {J : Type} [Fintype J]

theorem surjective_of_jetRestriction
    (c : J → Fin m → ℂ) (hc : Function.Injective c)
    (T : Fin m → ℕ) (e : Fin (m+1) → ℕ) (hepos : ∀ i, 0 < e i)
    (v : Fin (m+1) → ℚ) (hv : ∀ i, 0 < v i)
    (hT : ∀ i, v i.succ ≤ (T i : ℚ) * v 0)
    (R : ℚ) (he : ∀ i, R ≤ (e i : ℚ) * v i) (n : ℕ)
    (j : Spec (CommRingCat.of (PiExponentApprox.FramePolynomial m)) ⟶ X) [IsOpenImmersion j]
    (I : X.IdealSheafData) (A : LineBundle X) (frame : Frame j A)
    (hI : I.comap j = specIdeal (CompactLogJetIdeal.polynomialIdeal c T e))
    (hs : ((I^n).support : Set X) ⊆ j.opensRange)
    (hjet : Function.Surjective (jetRestriction I A n)) :
    Function.Surjective (fun s : Sections A n => fun k =>
      JetGeometry.rationalCoefficientPacket v (n * R)
        (FormalLogJet.formalJet (c k) (coefficient j A n frame s))) := by
  apply AffineJetPackets.packets_surjective_of_polynomialIdeal_quotient c hc T e hepos
    v hv hT R he n (coefficient j A n frame)
  exact AffineJetPolynomial.polynomialQuotient_surjective_of_jetRestriction
    I A n j frame (CompactLogJetIdeal.polynomialIdeal c T e) hI hs hjet

end PiExponent.AffineJetFramedPackets
end

end OAI
end

-- === MOD: OAI.NumberTheory.PiExponent.Jets.AdmissibleJetPackets ===
section
namespace OAI

noncomputable section
namespace PiExponent.AdmissibleJetPackets
open AlgebraicGeometry CategoryTheory TopologicalSpace
open PiExponentSeshadri.Geometry
open PiExponent.AdmissibleBlowupGeometry
open PiExponent.BlowupJetSurjectivity PiExponent.ExceptionalAffineChart
variable {ν Λ D : ℝ} (d : AdmissibleParameters ν Λ D)

public abbrev affineOpen := chartOpen (affineChart d)

public def sectionPolynomial (n : ℕ)
    (e : AffineJetCoefficientInterface.Frame (affineChart d) (hyperplane d)) :
    AffineJetCoefficientInterface.Sections (hyperplane d) n → PiExponentApprox.FramePolynomial d.m :=
  AffineJetCoefficientInterface.coefficient (affineChart d) (hyperplane d) n e

theorem formalPackets_surjective_of_jetRestriction (n : ℕ)
    (e : AffineJetCoefficientInterface.Frame (affineChart d) (hyperplane d))
    (hjet : Function.Surjective (jetRestriction (centerIdeal d) (hyperplane d) n)) :
    Function.Surjective (fun s j =>
      JetGeometry.rationalCoefficientPacket d.curveJetWeights (n * (scale d).radius)
        (FormalLogJet.formalJet (d.curveCenters j) (sectionPolynomial d n e s))) := by
  have hc : Function.Injective d.curveCenters := by
    let i : Fin d.m := ⟨0, by have := d.m_pos; omega⟩
    intro j k h
    exact d.curveCenters_injective i (congrFun h i)
  have he : ∀ i, (scale d).radius ≤ ((scale d).jetPowers i : ℚ) * d.curveJetWeights i := by
    intro i
    rw [mul_comm, (scale d).jetPowers_eq]
  have hs : (((centerIdeal d)^n).support : Set (compactification d)) ⊆
      (affineChart d).opensRange := by
    cases n with
    | zero => simp
    | succ n => simpa using centerIdeal_support_subset_chart d
  exact AffineJetFramedPackets.surjective_of_jetRestriction d.curveCenters hc
    (logCutoff d) (scale d).jetPowers (scale d).jetPowers_pos
    d.curveJetWeights d.curveJetWeights_pos (fun i => (logCutoff_strict d i).le)
    (scale d).radius he n (affineChart d) (centerIdeal d) (hyperplane d) e
    (centerIdeal_restrict d) hs hjet

end PiExponent.AdmissibleJetPackets
end

end OAI
end

-- === MOD: OAI.NumberTheory.PiExponent.LocalAlgebra.AssociatedPrimeAvoidance ===
section
namespace OAI

namespace PiExponent.GeometrySupport.AssociatedPrimeAvoidance
noncomputable section
open scoped BigOperators

theorem exists_regular_combination
    {K ι J : Type*} [Field K] [Infinite K] [Finite ι] [Fintype J]
    (R : ι → Type*) [∀ i, CommRing (R i)] [∀ i, Algebra K (R i)]
    [∀ i, IsNoetherianRing (R i)] (a : ∀ i, J → R i)
    (hspan : ∀ i, Ideal.span (Set.range (a i)) = ⊤) :
    ∃ c : J → K, ∀ i, (∑ j, c j • a i j) ∈ nonZeroDivisors (R i) := by
  classical
  let : Fintype ι := Fintype.ofFinite ι
  let (i : ι) : Fintype (associatedPrimes (R i) (R i)) :=
    (associatedPrimes.finite (R i) (R i)).fintype
  let B := (i : ι) × associatedPrimes (R i) (R i)
  let L (i : ι) : (J → K) →ₗ[K] R i := Fintype.linearCombination K (a i)
  let bad (b : B) : Submodule K (J → K) :=
    (b.2.val.restrictScalars K).comap (L b.1)
  have hbad : ∀ b : B, bad b ≠ ⊤ := by
    intro b hb
    apply b.2.property.isPrime.ne_top
    apply top_unique
    rw [← hspan b.1]
    apply Ideal.span_le.mpr
    rintro _ ⟨j, rfl⟩
    have hm : Pi.single j (1 : K) ∈ bad b := by
      rw [hb]
      trivial
    change Fintype.linearCombination K (a b.1) (Pi.single j 1) ∈ b.2.val at hm
    rw [Fintype.linearCombination_apply_single, one_smul] at hm
    exact hm
  obtain ⟨c, hc⟩ := Submodule.exists_forall_notMem_of_forall_ne_top bad hbad
  refine ⟨c, fun i => ?_⟩
  by_contra hn
  have hz : (∑ j, c j • a i j) ∈ (nonZeroDivisors (R i) : Set (R i))ᶜ := hn
  rw [← biUnion_associatedPrimes_eq_compl_nonZeroDivisors (R i)] at hz
  obtain ⟨P, hP, hmem⟩ := Set.mem_iUnion₂.mp hz
  apply hc ⟨i, ⟨P, hP⟩⟩
  change (∑ j, c j • a i j) ∈ P
  exact hmem

end
end PiExponent.GeometrySupport.AssociatedPrimeAvoidance

end OAI
end

-- === MOD: OAI.NumberTheory.PiExponent.Approximation.RegularSectionChoice ===
section
namespace OAI

namespace PiExponent.NumericalAmpleness
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open PiExponentSeshadri.Geometry PiExponentSeshadri.Frames
variable {X : Scheme.{0}}

theorem finite_affine_frame_cover [CompactSpace X] (L : LineBundle X) :
    ∃ l : ℕ, ∃ U : Fin l → X.affineOpens,
      (⨆ i, (U i).1) = ⊤ ∧
      Nonempty (∀ i, L.sheaf.restrict (U i).1.ι ≅ O (U i).1.toScheme) := by
  classical
  have h (x : X) : ∃ U : X.affineOpens, x ∈ U.1 ∧
      Nonempty (L.sheaf.restrict U.1.ι ≅ O U.1.toScheme) := by
    obtain ⟨U, hx, he, _⟩ := common_affine_frames L L x
    exact ⟨U, hx, he⟩
  choose U hx e using h
  obtain ⟨I,hI⟩ := isCompact_univ.elim_finite_subcover
    (fun x => ((U x).1 : Set X)) (fun x => (U x).1.isOpen)
    (by intro x _; exact Set.mem_iUnion.mpr ⟨x,hx x⟩)
  let E := (Fintype.equivFin I).symm
  refine ⟨Fintype.card I, fun j => U (E j).val, ?_, ?_⟩
  · apply top_unique
    intro x _
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp (hI (show x ∈ Set.univ from trivial))
    obtain ⟨hi,hx⟩ := Set.mem_iUnion.mp hi
    apply Opens.mem_iSup.mpr
    refine ⟨E.symm ⟨i,hi⟩,?_⟩
    change x ∈ (U (E (E.symm ⟨i,hi⟩)).val).1
    rw [Equiv.apply_symm_apply]
    exact hx
  · exact ⟨fun j => (e (E j).val).some⟩

theorem coefficients_span_top_of_section_cover (L : LineBundle X) {k : ℕ}
    (s : Fin k → GlobalSections X L.sheaf)
    (hs : (⨆ j, sectionOpen X (s j)) = ⊤)
    (U : X.affineOpens) (e : L.sheaf.restrict U.1.ι ≅ O U.1.toScheme) :
    Ideal.span (Set.range (fun j => coefficient e (restrictSection U.1.ι (s j)))) = ⊤ := by
  have : IsAffine U.1.toScheme := U.2
  have hc : (⨆ j, U.1.toScheme.basicOpen (coefficient e (restrictSection U.1.ι (s j)))) = ⊤ := by
    exact (iSup_congr fun j => (preimage_isoOpen (s j) U.1.ι e).symm).trans
      (U.1.ι.iSup_preimage_eq_top hs)
  apply (isAffineOpen_top U.1.toScheme).iSup_basicOpen_eq_self_iff.mp
  apply top_unique
  intro x _
  obtain ⟨j, hj⟩ := Opens.mem_iSup.mp (show x ∈ ⨆ j,
    U.1.toScheme.basicOpen (coefficient e (restrictSection U.1.ι (s j))) by rw [hc]; trivial)
  exact Opens.mem_iSup.mpr ⟨⟨_, Set.mem_range_self j⟩, hj⟩

public def localCoefficientAddHom (L : LineBundle X) (U : X.Opens)
    (e : L.sheaf.restrict U.ι ≅ O U.toScheme) :
    GlobalSections X L.sheaf →+ Γ(U.toScheme, ⊤) where
  toFun s := coefficient e (restrictSection U.ι s)
  map_zero' := by
    exact (congrArg (coefficient e) (restrictSection_zero U.ι)).trans (coefficient_zero e)
  map_add' s t := by
    simp only [coefficient, restrictSection]
    erw [(Scheme.Modules.restrictFunctor U.ι).map_add (f := s) (g := t),
      Preadditive.comp_add, Preadditive.add_comp]
    rfl

private theorem iso_inv_map_comp {C D : Type*} [Category C] [Category D]
    (F : C ⥤ D) {A B : C} {T : D} (e : F.obj A ≅ T) (f : A ⟶ A) (s : A ⟶ B) :
    e.inv ≫ F.map (f ≫ s) = ((e.inv ≫ F.map f) ≫ e.hom) ≫ e.inv ≫ F.map s := by
  simp only [Functor.map_comp, Category.assoc, Iso.hom_inv_id_assoc]

theorem localCoefficient_scalar (L : LineBundle X) (U : X.Opens)
    (e : L.sheaf.restrict U.ι ≅ O U.toScheme)
    (r : Γ(X, ⊤)) (s : GlobalSections X L.sheaf) :
    coefficient e (restrictSection U.ι (scalarEnd r ≫ s)) =
      U.ι.appTop r * coefficient e (restrictSection U.ι s) := by
  have hscalar : restrictSection U.ι (scalarEnd r) ≫
      (Scheme.Modules.restrictUnitIso U.ι).hom = scalarEnd (U.ι.appTop r) := by
    apply endValue_injective
    erw [endValue_restrict U.ι (scalarEnd r), endValue_scalarEnd, endValue_scalarEnd]
  have hrestrict : restrictSection U.ι (scalarEnd r ≫ s) =
      scalarEnd (U.ι.appTop r) ≫ restrictSection U.ι s := by
    rw [← hscalar]
    exact iso_inv_map_comp (Scheme.Modules.restrictFunctor U.ι)
      (Scheme.Modules.restrictUnitIso U.ι) (scalarEnd r) s
  rw [hrestrict]
  change endValue (scalarEnd (U.ι.appTop r) ≫ restrictSection U.ι s ≫ e.hom) = _
  rw [endValue_comp, endValue_scalarEnd]
  rfl

public def sectionLinearCombination (L : LineBundle X) {k : ℕ}
    (a : ℂ →+* Γ(X, ⊤)) (s : Fin k → GlobalSections X L.sheaf) (c : Fin k → ℂ) :
    GlobalSections X L.sheaf := ∑ j, scalarEnd (a (c j)) ≫ s j

theorem localCoefficient_linearCombination (L : LineBundle X) {k : ℕ}
    (a : ℂ →+* Γ(X, ⊤)) (s : Fin k → GlobalSections X L.sheaf) (c : Fin k → ℂ)
    (U : X.Opens) (e : L.sheaf.restrict U.ι ≅ O U.toScheme) :
    coefficient e (restrictSection U.ι (sectionLinearCombination L a s c)) =
      ∑ j, U.ι.appTop (a (c j)) * coefficient e (restrictSection U.ι (s j)) := by
  change localCoefficientAddHom L U e (∑ j, scalarEnd (a (c j)) ≫ s j) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro j _
  exact localCoefficient_scalar L U e _ _

theorem exists_mono_linearCombination_of_finite_cover [IsNoetherian X]
    (L : LineBundle X) {k : ℕ} (a : ℂ →+* Γ(X, ⊤))
    (s : Fin k → GlobalSections X L.sheaf)
    (hs : (⨆ j, sectionOpen X (s j)) = ⊤) :
    ∃ c : Fin k → ℂ, Mono (sectionLinearCombination L a s c) := by
  classical
  obtain ⟨l, U, hU, ⟨e⟩⟩ := finite_affine_frame_cover L
  let R (i : Fin l) : Type := Γ((U i).1.toScheme, ⊤)
  have hAff (i : Fin l) : IsAffine (U i).1.toScheme := (U i).2
  let alg (i : Fin l) : Algebra ℂ (R i) := ((U i).1.ι.appTop.hom.comp a).toAlgebra
  let (i : Fin l) : Algebra ℂ (R i) := alg i
  have hNoeth (i : Fin l) : IsNoetherianRing (R i) :=
    IsLocallyNoetherian.component_noetherian ⟨⊤, isAffineOpen_top (U i).1.toScheme⟩
  let b (i : Fin l) (j : Fin k) : R i := coefficient (e i) (restrictSection (U i).1.ι (s j))
  have hb (i : Fin l) : Ideal.span (Set.range (b i)) = ⊤ :=
    coefficients_span_top_of_section_cover L s hs (U i) (e i)
  obtain ⟨c, hc⟩ := GeometrySupport.AssociatedPrimeAvoidance.exists_regular_combination (K := ℂ) (ι := Fin l) (J := Fin k) R b hb
  refine ⟨c, section_mono_of_regular_affine_frames L _ ?_⟩
  intro x
  obtain ⟨i, hi⟩ := Opens.mem_iSup.mp (show x ∈ ⨆ i, (U i).1 by rw [hU]; trivial)
  refine ⟨U i, hi, e i, ?_⟩
  rw [localCoefficient_linearCombination]
  simpa only [R, b, Algebra.smul_def, RingHom.algebraMap_toAlgebra, RingHom.comp_apply] using hc i

theorem exists_mono_section_of_finite_cover [IsNoetherian X]
    (p : X ⟶ Spec (CommRingCat.of ℂ)) (L : LineBundle X) {k : ℕ}
    (s : Fin k → GlobalSections X L.sheaf)
    (hs : (⨆ j, sectionOpen X (s j)) = ⊤) :
    ∃ t : GlobalSections X L.sheaf, Mono t := by
  obtain ⟨c, hc⟩ := exists_mono_linearCombination_of_finite_cover L (baseScalars p) s hs
  exact ⟨sectionLinearCombination L (baseScalars p) s c, hc⟩

end
end PiExponent.NumericalAmpleness

end OAI
end

-- === MOD: OAI.NumberTheory.PiExponent.LocalAlgebra.CoherentExtFiniteness ===
section
namespace OAI

namespace PiExponent.CoherentExtFiniteness
noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry
open PiExponentSeshadri.Geometry

theorem finite_middle_of_exact {K U V W : Type*} [Field K]
    [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] [Module.Finite K U] [Module.Finite K W]
    (f : U →ₗ[K] V) (g : V →ₗ[K] W) (h : Function.Exact f g) :
    Module.Finite K V := by
  have he : Function.Exact f g.rangeRestrict := by
    intro x
    rw [Subtype.ext_iff]
    exact h x
  exact Module.Finite.of_exact he g.surjective_rangeRestrict

universe w v u t k
variable {K : Type k} [Field K] {C : Type u} [Category.{v} C] [Abelian C]
    [Linear K C] [HasExt.{w} C]

public def extLinearEquivBiproduct (A : C) {J : Type*} [Fintype J]
    {B : J → C} {c : Bicone B} (hc : c.IsBilimit) (q : ℕ) :
    Ext.{w} A c.pt q ≃ₗ[K] ∀ j, Ext.{w} A (B j) q :=
  { Ext.addEquivBiproduct A hc q with
    map_smul' := by
      intro a x
      funext j
      exact Ext.smul_comp x (Ext.mk₀ (c.π j)) (add_zero q) a }

theorem ext_finite_of_biproduct (A : C) {J : Type*} [Fintype J]
    {B : J → C} {c : Bicone B} (hc : c.IsBilimit) (q : ℕ)
    (hfinite : ∀ j, Module.Finite K (Ext.{w} A (B j) q)) :
    Module.Finite K (Ext.{w} A c.pt q) := by
  let (j : J) : Module.Finite K (Ext.{w} A (B j) q) := hfinite j
  exact Module.Finite.of_surjective (extLinearEquivBiproduct (K := K) A hc q).symm.toLinearMap
    (extLinearEquivBiproduct (K := K) A hc q).symm.surjective

public structure FiniteCohomologyPresentation {ι : Type t} (A : C) (F : ι → C) (i : ι) where
  kernel : ι
  middle : C
  left : F kernel ⟶ middle
  right : middle ⟶ F i
  comp_zero : left ≫ right = 0
  shortExact : (ShortComplex.mk left right comp_zero).ShortExact
  finite : ∀ q, Module.Finite K (Ext.{w} A middle q)

theorem ext_finite_of_presentations {ι : Type t} (A : C) (F : ι → C) (l : ℕ)
    (hbound : ∀ i q, l ≤ q → ∀ x : Ext.{w} A (F i) q, x = 0)
    (presentation : ∀ i, FiniteCohomologyPresentation (K := K) A F i)
    (i : ι) (q : ℕ) : Module.Finite K (Ext.{w} A (F i) q) := by
  have hdown : ∀ k q, l ≤ q + k → ∀ i, Module.Finite K (Ext.{w} A (F i) q) := by
    intro k
    induction k with
    | zero =>
      intro q hq i
      let : Subsingleton (Ext.{w} A (F i) q) :=
        ⟨fun x y => (hbound i q (by omega) x).trans (hbound i q (by omega) y).symm⟩
      infer_instance
    | succ k ih =>
      intro q hq i
      let P := presentation i
      let S := ShortComplex.mk P.left P.right P.comp_zero
      let : Module.Finite K (Ext.{w} A S.X₂ q) := P.finite q
      let : Module.Finite K (Ext.{w} A S.X₁ (q+1)) := ih (q+1) (by omega) P.kernel
      exact finite_middle_of_exact
        (PiExponentSeshadri.Cohomology.cohomologyMap₂ (K := K) A (S := S) q)
        (PiExponentSeshadri.Cohomology.cohomologyBoundary (K := K) A P.shortExact q)
        (PiExponentSeshadri.Cohomology.cohomology_exact₃ (K := K) A P.shortExact q)
  exact hdown l q (Nat.le_add_left _ _) i

variable {X : Scheme.{0}}

theorem cohomology_finite_of_biproduct
    (p : X ⟶ Spec (CommRingCat.of ℂ)) {J : Type*} [Fintype J]
    {B : J → X.Modules} {c : Bicone B} (hc : c.IsBilimit) (q : ℕ)
    (hfinite : ∀ j, letI := Module.compHom (cohomology (B j) q) (baseScalars p)
      FiniteDimensional ℂ (cohomology (B j) q)) :
    letI := Module.compHom (cohomology c.pt q) (baseScalars p)
    FiniteDimensional ℂ (cohomology c.pt q) := by
  let := sheafComplexLinear p
  have hfin : ∀ j, Module.Finite ℂ (Ext.{1} (structureSheaf X) (B j) q) := by
    intro j
    change @Module.Finite ℂ (cohomology (B j) q) _ _ (complexExtModule p (B j) q)
    rw [complexExtModule_eq]
    exact hfinite j
  have hf := ext_finite_of_biproduct (K := ℂ) (structureSheaf X) hc q hfin
  change @Module.Finite ℂ (cohomology c.pt q) _ _ (complexExtModule p c.pt q) at hf
  rw [complexExtModule_eq] at hf
  exact hf

public structure CoherentFinitePresentation (p : X ⟶ Spec (CommRingCat.of ℂ)) (M : X.Modules) where
  kernel : X.Modules
  kernel_coherent : kernel.IsFinitePresentation
  middle : X.Modules
  left : kernel ⟶ middle
  right : middle ⟶ M
  comp_zero : left ≫ right = 0
  shortExact : (ShortComplex.mk left right comp_zero).ShortExact
  middle_finite : ∀ q, letI := Module.compHom (cohomology middle q) (baseScalars p)
    FiniteDimensional ℂ (cohomology middle q)

theorem coherent_cohomology_finite_of_presentations
    [IsNoetherian X] [IsAffineHom (pullback.diagonal (terminal.from X))]
    (p : X ⟶ Spec (CommRingCat.of ℂ))
    (l : ℕ) (hl : 0 < l) (U : Fin l → X.Opens)
    (hU : ∀ i, IsAffineOpen (U i)) (hcover : (⨆ i, U i) = ⊤)
    (presentation : ∀ (M : X.Modules) [M.IsFinitePresentation],
      Nonempty (CoherentFinitePresentation p M))
    (M : X.Modules) [M.IsFinitePresentation] (q : ℕ) :
    letI := Module.compHom (cohomology M q) (baseScalars p)
    FiniteDimensional ℂ (cohomology M q) := by
  let := sheafComplexLinear p
  let F : {N : X.Modules // N.IsFinitePresentation} → X.Modules := Subtype.val
  let P (i : {N : X.Modules // N.IsFinitePresentation}) :
      FiniteCohomologyPresentation (K := ℂ) (structureSheaf X) F i := by
    letI : i.val.IsFinitePresentation := i.property
    let S := Classical.choice (presentation i.val)
    exact
      { kernel := ⟨S.kernel, S.kernel_coherent⟩
        middle := S.middle
        left := S.left
        right := S.right
        comp_zero := S.comp_zero
        shortExact := S.shortExact
        finite := fun n => by
          change @Module.Finite ℂ (cohomology S.middle n) _ _ (complexExtModule p S.middle n)
          rw [complexExtModule_eq]
          exact S.middle_finite n }
  have hbound : ∀ i n, l ≤ n → ∀ x : Ext.{1} (structureSheaf X) (F i) n, x = 0 := by
    intro i n hn x
    let : i.val.IsFinitePresentation := i.property
    let : i.val.IsQuasicoherent :=
      (SheafOfModules.IsFinitePresentation.exists_quasicoherentData i.val).choose.isQuasicoherent
    exact PiExponent.SerreVanishing.ext_eq_zero_of_affine_cover l hl U hU hcover i.val n hn x
  have hf := ext_finite_of_presentations (K := ℂ) (structureSheaf X) F l hbound P
    ⟨M, inferInstance⟩ q
  change @Module.Finite ℂ (cohomology M q) _ _ (complexExtModule p M q) at hf
  rw [complexExtModule_eq] at hf
  exact hf

end
end PiExponent.CoherentExtFiniteness

end OAI
end

-- === MOD: OAI.NumberTheory.PiExponent.Approximation.NegativeTwistPresentations ===
section
namespace OAI

namespace PiExponent.NegativeTwistPresentations
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
open PiExponentSeshadri.Geometry
open PiExponent.GeometrySupport.TwistPresentations
variable {X : Scheme.{0}}

public def cancelIso (M : X.Modules) (L N : LineBundle X)
    (e : moduleTensor X L.sheaf N.sheaf ≅ structureSheaf X) :
    moduleTensor X (moduleTensor X M L.sheaf) N.sheaf ≅ M :=
  moduleLineTensorAssoc M L N ≪≫ moduleTensorIso (Iso.refl M) e ≪≫ moduleTensorRightUnit M

variable (L N : LineBundle X) {M : X.Modules} {n : ℕ}
    (s : ((moduleTwistFunctor L n).obj M).GeneratingSections)
    (e : moduleTensor X (L.pow n).sheaf N.sheaf ≅ structureSheaf X)

public def presentationMap : moduleTensor X (SheafOfModules.free s.I) N.sheaf ⟶ M :=
  moduleTensorMap (s.π ≫ (moduleTwistPowerIso L M n).hom) (𝟙 N.sheaf) ≫
    (cancelIso M (L.pow n) N e).hom

public instance presentationMap_epi : Epi (presentationMap L N s e) := by
  let g : (SheafOfModules.free s.I : X.Modules) ⟶ moduleTensor X M (L.pow n).sheaf :=
    s.π ≫ (moduleTwistPowerIso L M n).hom
  let : Epi (C := X.Modules) s.π := s.epi
  let hg : Epi (C := X.Modules) g := epi_comp (C := X.Modules) s.π (moduleTwistPowerIso L M n).hom
  let : Epi (C := X.Modules) (moduleTensorMap g (𝟙 N.sheaf)) :=
    @moduleTensorMap_epi X _ _ g hg N
  exact epi_comp (C := X.Modules) (moduleTensorMap g (𝟙 N.sheaf))
    (cancelIso M (L.pow n) N e).hom

public def middleIsoBiproduct [Fintype s.I] [HasFiniteBiproducts X.Modules] :
    moduleTensor X (SheafOfModules.free s.I) N.sheaf ≅ ⨁ (fun _ : s.I => N.sheaf) :=
  twistFreeIsoBiproduct N 1 s.I ≪≫
    biproduct.mapIso (fun _ : s.I => moduleTensorRightUnit N.sheaf)

theorem middle_isFinitePresentation [hs : s.IsFiniteType] :
    (moduleTensor X (SheafOfModules.free s.I) N.sheaf).IsFinitePresentation := by
  let : Finite s.I := hs.finite
  have := PiExponent.FiniteGlobalPresentation.free_isFinitePresentation X s.I
  exact PiExponent.FiniteGlobalPresentation.moduleTwist_isFinitePresentation N 1
    (SheafOfModules.free s.I)

theorem kernel_isFinitePresentation [IsLocallyNoetherian X] [M.IsFinitePresentation]
    [s.IsFiniteType] : (kernel (presentationMap L N s e)).IsFinitePresentation := by
  have := middle_isFinitePresentation L N s
  let : M.IsQuasicoherent :=
    (SheafOfModules.IsFinitePresentation.exists_quasicoherentData M).choose.isQuasicoherent
  exact PiExponent.FiniteGlobalPresentation.kernel_isFinitePresentation (presentationMap L N s e)

theorem presentation_shortExact :
    (ShortComplex.mk (kernel.ι (presentationMap L N s e)) (presentationMap L N s e)
      (kernel.condition (presentationMap L N s e))).ShortExact :=
  { exact := ShortComplex.exact_kernel (presentationMap L N s e) }

theorem middle_cohomology_finite (p : X ⟶ Spec (CommRingCat.of ℂ)) [hs : s.IsFiniteType]
    (q : ℕ)
    (hN : letI := Module.compHom (cohomology N.sheaf q) (baseScalars p)
      FiniteDimensional ℂ (cohomology N.sheaf q)) :
    letI := Module.compHom
      (cohomology (moduleTensor X (SheafOfModules.free s.I) N.sheaf) q) (baseScalars p)
    FiniteDimensional ℂ (cohomology (moduleTensor X (SheafOfModules.free s.I) N.sheaf) q) := by
  let : Finite s.I := hs.finite
  let : Fintype s.I := Fintype.ofFinite s.I
  let : HasFiniteBiproducts X.Modules := Abelian.hasFiniteBiproducts
  let B := ⨁ (fun _ : s.I => N.sheaf)
  let := Module.compHom (cohomology B q) (baseScalars p)
  let := Module.compHom
    (cohomology (moduleTensor X (SheafOfModules.free s.I) N.sheaf) q) (baseScalars p)
  have : FiniteDimensional ℂ (cohomology B q) :=
    CoherentExtFiniteness.cohomology_finite_of_biproduct p
      (biproduct.isBilimit (fun _ : s.I => N.sheaf)) q (fun _ => hN)
  exact Module.Finite.of_surjective (cohomologyIso p (middleIsoBiproduct L N s) q).symm.toLinearMap
    (cohomologyIso p (middleIsoBiproduct L N s) q).symm.surjective

public def coherentFinitePresentation [IsLocallyNoetherian X] [M.IsFinitePresentation]
    (p : X ⟶ Spec (CommRingCat.of ℂ)) [s.IsFiniteType]
    (hN : ∀ q, letI := Module.compHom (cohomology N.sheaf q) (baseScalars p)
      FiniteDimensional ℂ (cohomology N.sheaf q)) :
    CoherentExtFiniteness.CoherentFinitePresentation p M where
  kernel := kernel (presentationMap L N s e)
  kernel_coherent := kernel_isFinitePresentation L N s e
  middle := moduleTensor X (SheafOfModules.free s.I) N.sheaf
  left := kernel.ι (presentationMap L N s e)
  right := presentationMap L N s e
  comp_zero := kernel.condition (presentationMap L N s e)
  shortExact := presentation_shortExact L N s e
  middle_finite := fun q => middle_cohomology_finite L N s p q (hN q)

end
end PiExponent.NegativeTwistPresentations

end OAI
end

-- === MOD: OAI.NumberTheory.PiExponent.LocalAlgebra.PositiveCoherentExtFiniteness ===
section
namespace OAI

noncomputable section

namespace PiExponent

namespace CoherentExtFiniteness
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
open PiExponentSeshadri.Geometry
variable {X : Scheme.{0}}

public structure PositiveCoherentFinitePresentation
    (p : X ⟶ Spec (CommRingCat.of ℂ)) (M : X.Modules) where
  kernel : X.Modules
  kernel_coherent : kernel.IsFinitePresentation
  middle : X.Modules
  left : kernel ⟶ middle
  right : middle ⟶ M
  comp_zero : left ≫ right = 0
  shortExact : (ShortComplex.mk left right comp_zero).ShortExact
  middle_finite : ∀ q, 0 < q → letI := Module.compHom (cohomology middle q) (baseScalars p)
    FiniteDimensional ℂ (cohomology middle q)

theorem positive_coherent_cohomology_finite_of_presentations
    [IsNoetherian X] [IsAffineHom (pullback.diagonal (terminal.from X))]
    (p : X ⟶ Spec (CommRingCat.of ℂ))
    (l : ℕ) (hl : 0 < l) (U : Fin l → X.Opens)
    (hU : ∀ i, IsAffineOpen (U i)) (hcover : (⨆ i, U i) = ⊤)
    (presentation : ∀ (M : X.Modules) [M.IsFinitePresentation],
      Nonempty (PositiveCoherentFinitePresentation p M))
    (M : X.Modules) [M.IsFinitePresentation] (q : ℕ) (hq : 0 < q) :
    letI := Module.compHom (cohomology M q) (baseScalars p)
    FiniteDimensional ℂ (cohomology M q) := by
  let := sheafComplexLinear p
  have hdown : ∀ k q, 0 < q → l ≤ q + k →
      ∀ (A : X.Modules) [A.IsFinitePresentation], Module.Finite ℂ (cohomology A q) := by
    intro k
    induction k with
    | zero =>
      intro q hq hbound A hA
      let : A.IsQuasicoherent :=
        (SheafOfModules.IsFinitePresentation.exists_quasicoherentData A).choose.isQuasicoherent
      have hz : ∀ x : cohomology A q, x = 0 :=
        PiExponent.SerreVanishing.ext_eq_zero_of_affine_cover l hl U hU hcover A q (by omega)
      let : Subsingleton (cohomology A q) := ⟨fun x y => (hz x).trans (hz y).symm⟩
      infer_instance
    | succ k ih =>
      intro q hq hbound A hA
      let P := Classical.choice (presentation A)
      let S := ShortComplex.mk P.left P.right P.comp_zero
      let : P.kernel.IsFinitePresentation := P.kernel_coherent
      let : Module.Finite ℂ (Ext.{1} (structureSheaf X) S.X₂ q) := by
        change @Module.Finite ℂ (cohomology P.middle q) _ _ (complexExtModule p P.middle q)
        rw [complexExtModule_eq]
        exact P.middle_finite q hq
      let : Module.Finite ℂ (Ext.{1} (structureSheaf X) S.X₁ (q+1)) :=
        ih (q+1) (by omega) (by omega) P.kernel
      exact finite_middle_of_exact
        (PiExponentSeshadri.Cohomology.cohomologyMap₂ (K := ℂ) (structureSheaf X) (S := S) q)
        (PiExponentSeshadri.Cohomology.cohomologyBoundary (K := ℂ) (structureSheaf X) P.shortExact q)
        (PiExponentSeshadri.Cohomology.cohomology_exact₃ (K := ℂ) (structureSheaf X) P.shortExact q)
  have hf := hdown l q hq (Nat.le_add_left _ _) M
  change @Module.Finite ℂ (cohomology M q) _ _ (complexExtModule p M q) at hf
  rw [complexExtModule_eq] at hf
  exact hf

end CoherentExtFiniteness

namespace NegativeTwistPresentations
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open PiExponentSeshadri.Geometry
variable {X : Scheme.{0}}

public def positiveCoherentFinitePresentation [IsLocallyNoetherian X]
    (L N : LineBundle X) {M : X.Modules} [M.IsFinitePresentation] {n : ℕ}
    (s : ((moduleTwistFunctor L n).obj M).GeneratingSections) [s.IsFiniteType]
    (e : moduleTensor X (L.pow n).sheaf N.sheaf ≅ structureSheaf X)
    (p : X ⟶ Spec (CommRingCat.of ℂ))
    (hN : ∀ q, 0 < q → letI := Module.compHom (cohomology N.sheaf q) (baseScalars p)
      FiniteDimensional ℂ (cohomology N.sheaf q)) :
    CoherentExtFiniteness.PositiveCoherentFinitePresentation p M where
  kernel := kernel (presentationMap L N s e)
  kernel_coherent := kernel_isFinitePresentation L N s e
  middle := moduleTensor X (SheafOfModules.free s.I) N.sheaf
  left := kernel.ι (presentationMap L N s e)
  right := presentationMap L N s e
  comp_zero := kernel.condition (presentationMap L N s e)
  shortExact := presentation_shortExact L N s e
  middle_finite := fun q hq => middle_cohomology_finite L N s p q (hN q hq)

end NegativeTwistPresentations

end PiExponent

end

end OAI
end

-- === MOD: OAI.NumberTheory.PiExponent.Geometry.CoherentProjectiveFinite ===
section
namespace OAI

namespace PiExponent.CoherentProjectiveFinite
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open PiExponentSeshadri.Geometry

variable {X Y : Scheme.{0}}

theorem coherent_cohomology_finite_of_standard_twists
    [IsNoetherian Y] [IsAffineHom (pullback.diagonal (terminal.from Y))]
    (p : Y ⟶ Spec (CommRingCat.of ℂ))
    (L : LineBundle Y) (l : ℕ) (hl : 0 < l)
    (s : Fin l → (structureSheaf Y ⟶ L.sheaf))
    (hcover : (⨆ i, PiExponentSeshadri.SectionOpens.isoOpen (s i)) = ⊤)
    (haffine : ∀ i, IsAffineOpen (PiExponentSeshadri.SectionOpens.isoOpen (s i)))
    (N : ℕ → LineBundle Y)
    (hpair : ∀ n, moduleTensor Y (L.pow n).sheaf (N n).sheaf ≅ structureSheaf Y)
    (hfinite : ∀ n q, letI := Module.compHom (cohomology (N n).sheaf q) (baseScalars p)
      FiniteDimensional ℂ (cohomology (N n).sheaf q))
    (M : Y.Modules) [M.IsFinitePresentation] (q : ℕ) :
    letI := Module.compHom (cohomology M q) (baseScalars p)
    FiniteDimensional ℂ (cohomology M q) := by
  apply CoherentExtFiniteness.coherent_cohomology_finite_of_presentations p
    l hl (fun i => PiExponentSeshadri.SectionOpens.isoOpen (s i)) haffine hcover _ M q
  intro A hA
  obtain ⟨n, hn⟩ := AmpleGlobalGeneration.eventual_global_generators_of_section_cover
    L A s hcover haffine
  obtain ⟨g, hg⟩ := hn n le_rfl
  let : g.IsFiniteType := hg
  exact ⟨NegativeTwistPresentations.coherentFinitePresentation L (N n) g (hpair n) p
    (hfinite n)⟩

theorem closed_coherent_cohomology_finite_of_standard_twists
    [IsNoetherian Y] [IsAffineHom (pullback.diagonal (terminal.from Y))]
    (f : X ⟶ Y) [IsClosedImmersion f]
    (p : Y ⟶ Spec (CommRingCat.of ℂ))
    (L : LineBundle Y) (l : ℕ) (hl : 0 < l)
    (s : Fin l → (structureSheaf Y ⟶ L.sheaf))
    (hcover : (⨆ i, PiExponentSeshadri.SectionOpens.isoOpen (s i)) = ⊤)
    (haffine : ∀ i, IsAffineOpen (PiExponentSeshadri.SectionOpens.isoOpen (s i)))
    (N : ℕ → LineBundle Y)
    (hpair : ∀ n, moduleTensor Y (L.pow n).sheaf (N n).sheaf ≅ structureSheaf Y)
    (hfinite : ∀ n q, letI := Module.compHom (cohomology (N n).sheaf q) (baseScalars p)
      FiniteDimensional ℂ (cohomology (N n).sheaf q))
    (M : X.Modules) [M.IsFinitePresentation] (q : ℕ) :
    letI := Module.compHom (cohomology M q) (baseScalars (f ≫ p))
    FiniteDimensional ℂ (cohomology M q) := by
  exact ClosedImmersionSerreTransfer.finiteDimensional_of_pushforward f p M q
    (coherent_cohomology_finite_of_standard_twists p L l hl s hcover haffine N hpair hfinite
      ((Scheme.Modules.pushforward f).obj M) q)

theorem positive_coherent_cohomology_finite_of_standard_twists
    [IsNoetherian Y] [IsAffineHom (pullback.diagonal (terminal.from Y))]
    (p : Y ⟶ Spec (CommRingCat.of ℂ))
    (L : LineBundle Y) (l : ℕ) (hl : 0 < l)
    (s : Fin l → (structureSheaf Y ⟶ L.sheaf))
    (hcover : (⨆ i, PiExponentSeshadri.SectionOpens.isoOpen (s i)) = ⊤)
    (haffine : ∀ i, IsAffineOpen (PiExponentSeshadri.SectionOpens.isoOpen (s i)))
    (N : ℕ → LineBundle Y)
    (hpair : ∀ n, moduleTensor Y (L.pow n).sheaf (N n).sheaf ≅ structureSheaf Y)
    (hfinite : ∀ n q, 0 < q → letI := Module.compHom (cohomology (N n).sheaf q) (baseScalars p)
      FiniteDimensional ℂ (cohomology (N n).sheaf q))
    (M : Y.Modules) [M.IsFinitePresentation] (q : ℕ) (hq : 0 < q) :
    letI := Module.compHom (cohomology M q) (baseScalars p)
    FiniteDimensional ℂ (cohomology M q) := by
  apply CoherentExtFiniteness.positive_coherent_cohomology_finite_of_presentations p
    l hl (fun i => PiExponentSeshadri.SectionOpens.isoOpen (s i)) haffine hcover _ M q hq
  intro A hA
  obtain ⟨n, hn⟩ := AmpleGlobalGeneration.eventual_global_generators_of_section_cover
    L A s hcover haffine
  obtain ⟨g, hg⟩ := hn n le_rfl
  let : g.IsFiniteType := hg
  exact ⟨NegativeTwistPresentations.positiveCoherentFinitePresentation L (N n) g (hpair n) p
    (hfinite n)⟩

theorem closed_positive_coherent_cohomology_finite_of_standard_twists
    [IsNoetherian Y] [IsAffineHom (pullback.diagonal (terminal.from Y))]
    (f : X ⟶ Y) [IsClosedImmersion f]
    (p : Y ⟶ Spec (CommRingCat.of ℂ))
    (L : LineBundle Y) (l : ℕ) (hl : 0 < l)
    (s : Fin l → (structureSheaf Y ⟶ L.sheaf))
    (hcover : (⨆ i, PiExponentSeshadri.SectionOpens.isoOpen (s i)) = ⊤)
    (haffine : ∀ i, IsAffineOpen (PiExponentSeshadri.SectionOpens.isoOpen (s i)))
    (N : ℕ → LineBundle Y)
    (hpair : ∀ n, moduleTensor Y (L.pow n).sheaf (N n).sheaf ≅ structureSheaf Y)
    (hfinite : ∀ n q, 0 < q → letI := Module.compHom (cohomology (N n).sheaf q) (baseScalars p)
      FiniteDimensional ℂ (cohomology (N n).sheaf q))
    (M : X.Modules) [M.IsFinitePresentation] (q : ℕ) (hq : 0 < q) :
    letI := Module.compHom (cohomology M q) (baseScalars (f ≫ p))
    FiniteDimensional ℂ (cohomology M q) := by
  exact ClosedImmersionSerreTransfer.finiteDimensional_of_pushforward f p M q
    (positive_coherent_cohomology_finite_of_standard_twists p L l hl s hcover haffine N hpair hfinite
      ((Scheme.Modules.pushforward f).obj M) q hq)

end
end PiExponent.CoherentProjectiveFinite

end OAI
end

-- === MOD: OAI.NumberTheory.PiExponent.LocalAlgebra.CoherentInverseFinite ===
section
namespace OAI

namespace PiExponent.CoherentProjectiveFinite
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open PiExponentSeshadri.Geometry
variable {X Y : Scheme.{0}}

theorem positive_coherent_cohomology_finite_of_inverse_powers
    [IsNoetherian Y] [IsAffineHom (pullback.diagonal (terminal.from Y))]
    (p : Y ⟶ Spec (CommRingCat.of ℂ))
    (L : LineBundle Y) (l : ℕ) (hl : 0 < l)
    (s : Fin l → (structureSheaf Y ⟶ L.sheaf))
    (hcover : (⨆ i, PiExponentSeshadri.SectionOpens.isoOpen (s i)) = ⊤)
    (haffine : ∀ i, IsAffineOpen (PiExponentSeshadri.SectionOpens.isoOpen (s i)))
    (hfinite : ∀ n q, 0 < q →
      letI := Module.compHom (cohomology (L.pow n).inverse.sheaf q) (baseScalars p)
      FiniteDimensional ℂ (cohomology (L.pow n).inverse.sheaf q))
    (M : Y.Modules) [M.IsFinitePresentation] (q : ℕ) (hq : 0 < q) :
    letI := Module.compHom (cohomology M q) (baseScalars p)
    FiniteDimensional ℂ (cohomology M q) :=
  positive_coherent_cohomology_finite_of_standard_twists p L l hl s hcover haffine
    (fun n => (L.pow n).inverse) (fun n => lineTensorInverseIso (L.pow n)) hfinite M q hq

theorem closed_positive_coherent_cohomology_finite_of_inverse_powers
    [IsNoetherian Y] [IsAffineHom (pullback.diagonal (terminal.from Y))]
    (f : X ⟶ Y) [IsClosedImmersion f] (p : Y ⟶ Spec (CommRingCat.of ℂ))
    (L : LineBundle Y) (l : ℕ) (hl : 0 < l)
    (s : Fin l → (structureSheaf Y ⟶ L.sheaf))
    (hcover : (⨆ i, PiExponentSeshadri.SectionOpens.isoOpen (s i)) = ⊤)
    (haffine : ∀ i, IsAffineOpen (PiExponentSeshadri.SectionOpens.isoOpen (s i)))
    (hfinite : ∀ n q, 0 < q →
      letI := Module.compHom (cohomology (L.pow n).inverse.sheaf q) (baseScalars p)
      FiniteDimensional ℂ (cohomology (L.pow n).inverse.sheaf q))
    (M : X.Modules) [M.IsFinitePresentation] (q : ℕ) (hq : 0 < q) :
    letI := Module.compHom (cohomology M q) (baseScalars (f ≫ p))
    FiniteDimensional ℂ (cohomology M q) :=
  closed_positive_coherent_cohomology_finite_of_standard_twists f p L l hl s hcover haffine
    (fun n => (L.pow n).inverse) (fun n => lineTensorInverseIso (L.pow n)) hfinite M q hq

theorem coherent_cohomology_finite_of_inverse_powers
    [IsNoetherian Y] [IsAffineHom (pullback.diagonal (terminal.from Y))]
    (p : Y ⟶ Spec (CommRingCat.of ℂ))
    (L : LineBundle Y) (l : ℕ) (hl : 0 < l)
    (s : Fin l → (structureSheaf Y ⟶ L.sheaf))
    (hcover : (⨆ i, PiExponentSeshadri.SectionOpens.isoOpen (s i)) = ⊤)
    (haffine : ∀ i, IsAffineOpen (PiExponentSeshadri.SectionOpens.isoOpen (s i)))
    (hfinite : ∀ n q,
      letI := Module.compHom (cohomology (L.pow n).inverse.sheaf q) (baseScalars p)
      FiniteDimensional ℂ (cohomology (L.pow n).inverse.sheaf q))
    (M : Y.Modules) [M.IsFinitePresentation] (q : ℕ) :
    letI := Module.compHom (cohomology M q) (baseScalars p)
    FiniteDimensional ℂ (cohomology M q) :=
  coherent_cohomology_finite_of_standard_twists p L l hl s hcover haffine
    (fun n => (L.pow n).inverse) (fun n => lineTensorInverseIso (L.pow n)) hfinite M q

theorem closed_coherent_cohomology_finite_of_inverse_powers
    [IsNoetherian Y] [IsAffineHom (pullback.diagonal (terminal.from Y))]
    (f : X ⟶ Y) [IsClosedImmersion f] (p : Y ⟶ Spec (CommRingCat.of ℂ))
    (L : LineBundle Y) (l : ℕ) (hl : 0 < l)
    (s : Fin l → (structureSheaf Y ⟶ L.sheaf))
    (hcover : (⨆ i, PiExponentSeshadri.SectionOpens.isoOpen (s i)) = ⊤)
    (haffine : ∀ i, IsAffineOpen (PiExponentSeshadri.SectionOpens.isoOpen (s i)))
    (hfinite : ∀ n q,
      letI := Module.compHom (cohomology (L.pow n).inverse.sheaf q) (baseScalars p)
      FiniteDimensional ℂ (cohomology (L.pow n).inverse.sheaf q))
    (M : X.Modules) [M.IsFinitePresentation] (q : ℕ) :
    letI := Module.compHom (cohomology M q) (baseScalars (f ≫ p))
    FiniteDimensional ℂ (cohomology M q) :=
  closed_coherent_cohomology_finite_of_standard_twists f p L l hl s hcover haffine
    (fun n => (L.pow n).inverse) (fun n => lineTensorInverseIso (L.pow n)) hfinite M q

end
end PiExponent.CoherentProjectiveFinite

end OAI
end

-- === MOD: OAI.NumberTheory.PiExponent.Geometry.ProjectiveCoordinateFinite ===
section
namespace OAI

namespace PiExponent.GeometrySupport.ProjectiveCoordinateFinite
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open PiExponentSeshadri.Geometry PiExponentSeshadri.Projective
open ProjectiveTupleCharts
noncomputable local instance inst_Geometry_ProjectiveCoordinateFinite_1 {σ R : Type*} [CommSemiring R] : GradedAlgebra (MvPolynomial.homogeneousSubmodule σ R) := MvPolynomial.gradedAlgebra
variable {X Y : Scheme.{0}} {K σ : Type} [Field K] [Fintype σ]

set_option maxRecDepth 4000 in
theorem inversePower_cohomology_finite [IsNoetherian X]
    [IsAffineHom (pullback.diagonal (terminal.from X))]
    (L : LineBundle X) (s : σ → (structureSheaf X ⟶ L.sheaf)) (k : K →+* Γ(X,⊤))
    (hc : (⨆ i, PiExponentSeshadri.SectionOpens.isoOpen (s i)) = ⊤)
    (f : X ≅ Proj (PolyGrade K σ)) (hf : sectionsMorphism k s hc = f.hom)
    (n q : ℕ) :
    letI := Module.compHom (cohomology (L.pow n).inverse.sheaf q) k
    Module.Finite K (cohomology (L.pow n).inverse.sheaf q) := by
  let := LineBundleCoherent.lineBundle_isFinitePresentation (L.pow n).inverse
  let : (L.pow n).inverse.sheaf.IsQuasicoherent :=
    (SheafOfModules.IsFinitePresentation.exists_quasicoherentData
      (L.pow n).inverse.sheaf).choose.isQuasicoherent
  exact ActualLaurentExtFinite.cohomology_finite k
    (negativeCoordinateLaurentPresentation L.sheaf s k hc f hf n _
      (lineTensorInverseIso (L.pow n)))
    (negativeCoordinateLaurentPresentation_smul L.sheaf s k hc f hf n _
      (lineTensorInverseIso (L.pow n)))
    hc.ge
    (fun r t => IsAffineOpen.iInf
      (fun i => coordinateOpen_isAffine L.sheaf s k hc f hf (t i))) q

theorem coordinateBundle_cohomology_finite [IsNoetherian X]
    [IsAffineHom (pullback.diagonal (terminal.from X))]
    (p : X ⟶ Spec (CommRingCat.of ℂ)) (L : LineBundle X) (l : ℕ) (hl : 0 < l)
    (s : Fin l → (structureSheaf X ⟶ L.sheaf))
    (hc : (⨆ i, PiExponentSeshadri.SectionOpens.isoOpen (s i)) = ⊤)
    (f : X ≅ Proj (PolyGrade ℂ (Fin l)))
    (hf : sectionsMorphism (baseScalars p) s hc = f.hom)
    (M : X.Modules) [M.IsFinitePresentation] (q : ℕ) :
    letI := Module.compHom (cohomology M q) (baseScalars p)
    FiniteDimensional ℂ (cohomology M q) := by
  exact CoherentProjectiveFinite.coherent_cohomology_finite_of_inverse_powers
    p L l hl s hc (coordinateOpen_isAffine L.sheaf s (baseScalars p) hc f hf)
    (inversePower_cohomology_finite L s (baseScalars p) hc f hf) M q

theorem closed_coordinateBundle_cohomology_finite [IsNoetherian Y]
    [IsAffineHom (pullback.diagonal (terminal.from Y))]
    (i : X ⟶ Y) [IsClosedImmersion i]
    (p : Y ⟶ Spec (CommRingCat.of ℂ)) (L : LineBundle Y) (l : ℕ) (hl : 0 < l)
    (s : Fin l → (structureSheaf Y ⟶ L.sheaf))
    (hc : (⨆ j, PiExponentSeshadri.SectionOpens.isoOpen (s j)) = ⊤)
    (f : Y ≅ Proj (PolyGrade ℂ (Fin l)))
    (hf : sectionsMorphism (baseScalars p) s hc = f.hom)
    (M : X.Modules) [M.IsFinitePresentation] (q : ℕ) :
    letI := Module.compHom (cohomology M q) (baseScalars (i ≫ p))
    FiniteDimensional ℂ (cohomology M q) := by
  exact CoherentProjectiveFinite.closed_coherent_cohomology_finite_of_inverse_powers
    i p L l hl s hc (coordinateOpen_isAffine L.sheaf s (baseScalars p) hc f hf)
    (inversePower_cohomology_finite L s (baseScalars p) hc f hf) M q

end
end PiExponent.GeometrySupport.ProjectiveCoordinateFinite

end OAI
end

-- === MOD: OAI.NumberTheory.PiExponent.Cohomology.CohomologyFinite ===
section
namespace OAI

namespace PiExponent.CohomologyFiniteness
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open PiExponentSeshadri.Geometry PiExponentSeshadri.Projective
open GeometrySupport.ProjectiveCoordinateFinite
noncomputable local instance inst_Cohomology_CohomologyFinite_1 {σ R : Type*} [CommSemiring R] : GradedAlgebra (MvPolynomial.homogeneousSubmodule σ R) := MvPolynomial.gradedAlgebra
variable {X Y : Scheme.{0}}

public def CohomologyFinite (p : X ⟶ Spec (CommRingCat.of ℂ)) (M : X.Modules) (q : ℕ) : Prop :=
  letI := Module.compHom (cohomology M q) (baseScalars p)
  FiniteDimensional ℂ (cohomology M q)

theorem finiteDimensional (p : X ⟶ Spec (CommRingCat.of ℂ)) (M : X.Modules) (q : ℕ)
    (h : CohomologyFinite p M q) :
    letI := Module.compHom (cohomology M q) (baseScalars p)
    FiniteDimensional ℂ (cohomology M q) := h

theorem coordinateBundle_finite [IsNoetherian X]
    [IsAffineHom (pullback.diagonal (terminal.from X))]
    (p : X ⟶ Spec (CommRingCat.of ℂ)) (L : LineBundle X) (l : ℕ) (hl : 0 < l)
    (s : Fin l → (structureSheaf X ⟶ L.sheaf))
    (hc : (⨆ i, PiExponentSeshadri.SectionOpens.isoOpen (s i)) = ⊤)
    (f : X ≅ Proj (PolyGrade ℂ (Fin l)))
    (hf : sectionsMorphism (baseScalars p) s hc = f.hom)
    (M : X.Modules) [M.IsFinitePresentation] (q : ℕ) : CohomologyFinite p M q :=
  coordinateBundle_cohomology_finite p L l hl s hc f hf M q

theorem closedPushforward_finite (i : X ⟶ Y) [IsClosedImmersion i]
    (p : Y ⟶ Spec (CommRingCat.of ℂ)) (M : X.Modules) (q : ℕ)
    (h : CohomologyFinite p ((Scheme.Modules.pushforward i).obj M) q) :
    CohomologyFinite (i ≫ p) M q :=
  ClosedImmersionSerreTransfer.finiteDimensional_of_pushforward i p M q h

end
end PiExponent.CohomologyFiniteness

end OAI
end

-- === MOD: OAI.NumberTheory.PiExponent.Geometry.ProjectiveFiniteCoordinates ===
section
namespace OAI

noncomputable section

namespace PiExponent

namespace CohomologyFiniteness
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open PiExponentSeshadri.Geometry PiExponentSeshadri.Projective
open GeometrySupport.ProjectiveCoordinateFinite
noncomputable local instance inst_Geometry_ProjectiveFiniteCoordinates_1 {σ R : Type*} [CommSemiring R] : GradedAlgebra (MvPolynomial.homogeneousSubmodule σ R) := MvPolynomial.gradedAlgebra

variable {X : Scheme.{0}} {σ : Type} [Fintype σ] [Nonempty σ]

theorem finiteIndex_coordinateBundle_finite [IsNoetherian X]
    [IsAffineHom (pullback.diagonal (terminal.from X))]
    (p : X ⟶ Spec (CommRingCat.of ℂ)) (L : LineBundle X)
    (s : σ → (structureSheaf X ⟶ L.sheaf))
    (hc : (⨆ i, PiExponentSeshadri.SectionOpens.isoOpen (s i)) = ⊤)
    (f : X ≅ Proj (PolyGrade ℂ σ))
    (hf : sectionsMorphism (baseScalars p) s hc = f.hom)
    (M : X.Modules) [M.IsFinitePresentation] (q : ℕ) : CohomologyFinite p M q := by
  let e := Fintype.equivFin σ
  let t : Fin (Fintype.card σ) → (structureSheaf X ⟶ L.sheaf) := fun i => s (e.symm i)
  have ht : (⨆ i, PiExponentSeshadri.SectionOpens.isoOpen (t i)) = ⊤ :=
    (Equiv.iSup_comp (g := fun j => PiExponentSeshadri.SectionOpens.isoOpen (s j)) e.symm).trans hc
  exact CoherentProjectiveFinite.coherent_cohomology_finite_of_inverse_powers
    p L (Fintype.card σ) Fintype.card_pos t ht
    (fun i => GeometrySupport.ProjectiveTupleCharts.coordinateOpen_isAffine L.sheaf s (baseScalars p) hc f hf (e.symm i))
    (inversePower_cohomology_finite L s (baseScalars p) hc f hf) M q

end CohomologyFiniteness

namespace ProjectiveFiniteCoordinates
open AlgebraicGeometry CategoryTheory TopologicalSpace
open PiExponentSeshadri.Geometry PiExponentSeshadri.Projective
open ProjectiveO1 CohomologyFiniteness
noncomputable local instance inst_Geometry_ProjectiveFiniteCoordinates_2 {σ R : Type*} [CommSemiring R] : GradedAlgebra (MvPolynomial.homogeneousSubmodule σ R) := MvPolynomial.gradedAlgebra
variable {X : Scheme.{0}} {σ : Type} [Finite σ] [Nonempty σ]

theorem projectiveSpace_cohomology_finite
    (M : (projectiveSpace ℂ σ).Modules) [M.IsFinitePresentation] (q : ℕ) :
    CohomologyFinite (polynomialProjectiveProjection ℂ σ) M q := by
  let : Fintype σ := Fintype.ofFinite σ
  have hid : sectionsMorphism
      (X := projectiveSpace ℂ σ) (K := ℂ) (σ := σ)
      (M := (lineBundle (R := ℂ) (σ := σ)).sheaf)
      (baseScalars (polynomialProjectiveProjection ℂ σ))
      (coordinateSection (R := ℂ) (σ := σ))
      (coordinateSection_cover (R := ℂ) (σ := σ)) =
      (Iso.refl (projectiveSpace ℂ σ)).hom :=
    coordinate_sectionsMorphism_identity (R := ℂ) (σ := σ)
  exact finiteIndex_coordinateBundle_finite (X := projectiveSpace ℂ σ)
    (polynomialProjectiveProjection ℂ σ)
    (lineBundle (R := ℂ) (σ := σ)) (coordinateSection (R := ℂ) (σ := σ))
    (coordinateSection_cover (R := ℂ) (σ := σ))
    (Iso.refl (projectiveSpace ℂ σ)) hid M q

theorem projectiveEmbedding_cohomology_finite
    (i : X ⟶ projectiveSpace ℂ σ) [IsClosedImmersion i]
    (M : X.Modules) [M.IsFinitePresentation] (q : ℕ) :
    letI := Module.compHom (cohomology M q)
      (baseScalars (i ≫ polynomialProjectiveProjection ℂ σ))
    FiniteDimensional ℂ (cohomology M q) := by
  exact finiteDimensional (i ≫ polynomialProjectiveProjection ℂ σ) M q
    (closedPushforward_finite i (polynomialProjectiveProjection ℂ σ) M q
      (projectiveSpace_cohomology_finite ((Scheme.Modules.pushforward i).obj M) q))

theorem projectiveOver_cohomology_finite (p : X ⟶ Spec (CommRingCat.of ℂ))
    (i : X ⟶ projectiveSpace ℂ σ) [IsClosedImmersion i]
    (hi : i ≫ polynomialProjectiveProjection ℂ σ = p)
    (M : X.Modules) [M.IsFinitePresentation] (q : ℕ) :
    letI := Module.compHom (cohomology M q) (baseScalars p)
    FiniteDimensional ℂ (cohomology M q) := by
  subst p
  exact projectiveEmbedding_cohomology_finite i M q

end ProjectiveFiniteCoordinates

end PiExponent

end

end OAI
end

-- === MOD: OAI.NumberTheory.PiExponent.Cohomology.AmpleCohomologyFinite ===
section
namespace OAI

noncomputable section
namespace PiExponent.AmpleCohomologyFinite
open AlgebraicGeometry CategoryTheory TopologicalSpace
open PiExponentSeshadri.Geometry PiExponentSeshadri.Projective
noncomputable local instance inst_Cohomology_AmpleCohomologyFinite_1 {σ R : Type*} [CommSemiring R] : GradedAlgebra (MvPolynomial.homogeneousSubmodule σ R) := MvPolynomial.gradedAlgebra
variable {X : Scheme.{0}}

theorem projectiveBase_eq_polynomialProjectiveProjection
    {R σ : Type} [CommRing R] :
    projectiveBase (K := R) (σ := σ) = polynomialProjectiveProjection R σ := by
  rfl

theorem cohomology_finite_of_ample [Nonempty X]
    (p : X ⟶ Spec (CommRingCat.of ℂ)) [IsProper p]
    (H : LineBundle X) (hH : H.IsAmple)
    (M : X.Modules) [M.IsFinitePresentation] (q : ℕ) :
    letI := Module.compHom (cohomology M q) (baseScalars p)
    FiniteDimensional ℂ (cohomology M q) := by
  classical
  let : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian p
  let : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace p
  let : IsNoetherian X := ⟨⟩
  obtain ⟨d, hd, σ, hσ, s, hs, hclosed⟩ := H.ample_projective_sections_noetherian p hH
  let : Fintype σ := hσ
  have : Nonempty σ := by
    obtain ⟨x⟩ : Nonempty X := inferInstance
    have hx : x ∈ (⨆ i, PiExponentSeshadri.SectionOpens.isoOpen (s i)) := by
      rw [hs]
      trivial
    obtain ⟨i, -⟩ := Opens.mem_iSup.mp hx
    exact ⟨i⟩
  let k : ℂ →+* Γ(X, ⊤) := baseScalars p
  let i : X ⟶ ProjectiveO1.projectiveSpace ℂ σ := sectionsMorphism k s hs
  have : IsClosedImmersion i := hclosed
  have hover : i ≫ polynomialProjectiveProjection ℂ σ = p := by
    rw [← projectiveBase_eq_polynomialProjectiveProjection]
    exact (sectionsMorphism_over k s hs).trans (toSpec_scalarMap p)
  exact ProjectiveFiniteCoordinates.projectiveOver_cohomology_finite p i hover M q

end PiExponent.AmpleCohomologyFinite

end

end OAI
end

-- === MOD: OAI.NumberTheory.PiExponent.LocalAlgebra.SectionZeroIdeal ===
section
namespace OAI

namespace PiExponent.SectionZeroIdeal
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open PiExponentSeshadri.Geometry PiExponentSeshadri.Frames
open PiExponent.SectionImageIdeal PiExponent.InverseFrames
variable {X : Scheme.{0}}

public def zeroIdeal (L : LineBundle X) (s : GlobalSections X L.sheaf) : X.IdealSheafData := by
  letI := PiExponent.GeometrySupport.LineBundleCoherent.lineBundle_isFinitePresentation L.inverse
  letI : L.inverse.sheaf.IsQuasicoherent :=
    (SheafOfModules.IsFinitePresentation.exists_quasicoherentData L.inverse.sheaf).choose.isQuasicoherent
  exact imageIdealSheaf (L.dualSection s)

theorem zeroIdeal_on_frame (L : LineBundle X) (s : GlobalSections X L.sheaf)
    (U : X.affineOpens) (e : L.sheaf.restrict U.1.ι ≅ structureSheaf U.1.toScheme) :
    (zeroIdeal L s).ideal U =
      Ideal.span {U.1.topIso.hom (coefficient e (restrictSection U.1.ι s))} := by
  let := PiExponent.GeometrySupport.LineBundleCoherent.lineBundle_isFinitePresentation L.inverse
  let : L.inverse.sheaf.IsQuasicoherent :=
    (SheafOfModules.IsFinitePresentation.exists_quasicoherentData L.inverse.sheaf).choose.isQuasicoherent
  change (imageIdealSheaf (L.dualSection s)).ideal U = _
  rw [imageIdealSheaf_on_frame (L.dualSection s) U
    (inverseOpenFrame (lineTensorInverseIso L) U.1 e), dualSection_restrict_coefficient]

theorem zeroIdeal_ne_bot [IsIntegral X] (L : LineBundle X)
    (s : GlobalSections X L.sheaf) (hs : s ≠ 0) : zeroIdeal L s ≠ ⊥ := by
  obtain ⟨x⟩ : Nonempty X := inferInstance
  obtain ⟨V,hxV,⟨eV⟩⟩ := L.locallyRankOne x
  obtain ⟨U,hU,hxU,hUV⟩ := exists_isAffineOpen_mem_and_subset hxV
  let e := restrictOpenFrame hUV eV
  let : Nonempty U := ⟨⟨x,hxU⟩⟩
  intro h
  have hi := zeroIdeal_on_frame L s ⟨U,hU⟩ e
  rw [h] at hi
  have hz : U.topIso.hom (coefficient e (restrictSection U.ι s)) = 0 := by
    have hm := Ideal.subset_span (Set.mem_singleton
      (U.topIso.hom (coefficient e (restrictSection U.ι s))))
    rw [← hi] at hm
    exact hm
  have hc : coefficient e (restrictSection U.ι s) = 0 := by
    exact (map_eq_zero_iff _ (ConcreteCategory.bijective_of_isIso U.topIso.hom).injective).mp hz
  apply hs
  apply L.restricted_coefficient_injective U.ι e
  exact hc.trans ((congrArg (coefficient e) (restrictSection_zero U.ι)).trans
    (coefficient_zero e)).symm

theorem zeroIdeal_not_surjective [IsIntegral X] (L : LineBundle X)
    (s : GlobalSections X L.sheaf) (hs : s ≠ 0) :
    ¬ Function.Surjective (zeroIdeal L s).subschemeι := by
  intro h
  apply zeroIdeal_ne_bot L s hs
  apply Scheme.IdealSheafData.support_eq_top_iff.mp
  apply TopologicalSpace.Closeds.ext
  rw [← Scheme.IdealSheafData.range_subschemeι]
  exact Set.range_eq_univ.mpr h

end
end PiExponent.SectionZeroIdeal

end OAI
end

-- === MOD: OAI.NumberTheory.PiExponent.Approximation.SectionZeroSupport ===
section
namespace OAI

namespace PiExponent.SectionZeroIdeal
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open PiExponentSeshadri.Geometry PiExponentSeshadri.Frames
open PiExponent.InverseFrames PiExponent.SectionImageSupport
variable {X : Scheme.{0}}

theorem dualSection_isoOpen (L : LineBundle X) (s : GlobalSections X L.sheaf) :
    PiExponentSeshadri.SectionOpens.isoOpen (L.dualSection s) = sectionOpen X s := by
  ext x
  obtain ⟨U,hx,⟨e⟩⟩ := L.locallyRankOne x
  change (⟨x,hx⟩ : U.toScheme) ∈ U.ι ⁻¹ᵁ PiExponentSeshadri.SectionOpens.isoOpen (L.dualSection s) ↔
    (⟨x,hx⟩ : U.toScheme) ∈ U.ι ⁻¹ᵁ PiExponentSeshadri.SectionOpens.isoOpen s
  erw [isoOpen_preimage_on_frame (L.dualSection s) U
    (inverseOpenFrame (lineTensorInverseIso L) U e), dualSection_restrict_coefficient,
    preimage_isoOpen s U.ι e]

theorem zeroIdeal_support (L : LineBundle X) (s : GlobalSections X L.sheaf) :
    ((zeroIdeal L s).support : Set X) = (sectionOpen X s : Set X)ᶜ := by
  let := PiExponent.GeometrySupport.LineBundleCoherent.lineBundle_isFinitePresentation L.inverse
  let : SheafOfModules.IsQuasicoherent L.inverse.sheaf :=
    (SheafOfModules.IsFinitePresentation.exists_quasicoherentData L.inverse.sheaf).choose.isQuasicoherent
  change ((PiExponent.SectionImageIdeal.imageIdealSheaf (L.dualSection s)).support : Set X) = _
  rw [imageIdealSheaf_support, dualSection_isoOpen]

end
end PiExponent.SectionZeroIdeal

end OAI
end

-- === MOD: OAI.NumberTheory.PiExponent.Cohomology.EulerSupportDimension ===
section
namespace OAI

namespace PiExponent.NumericalAmpleness
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open PiExponentSeshadri.Geometry PiExponentSeshadri.Frames
open PiExponent.SectionZeroIdeal
open scoped nonZeroDivisors

theorem dimension_le_of_local_bound {T : Type*} [TopologicalSpace T] (d : ℕ)
    (h : ∀ x : T, ∃ U : Opens T, x ∈ U ∧ topologicalKrullDim U ≤ d) :
    topologicalKrullDim T ≤ d := by
  rw [← ENat.WithBot.lt_add_one_iff]
  suffices topologicalKrullDim T < ((d+1 : ℕ) : WithBot ℕ∞) by
    simpa only [Nat.cast_add, Nat.cast_one] using this
  apply Order.krullDim_lt_coe_iff.mpr
  intro c
  obtain ⟨x, hx⟩ := c.head.isIrreducible.nonempty
  obtain ⟨U, hxU, hU⟩ := h x
  let e := IrreducibleCloseds.orderIsoOfIsOpenEmbedding
    (Subtype.val : U → T) U.isOpen.isOpenEmbedding_subtypeVal
  have hm (i : Fin (c.length + 1)) :
      ((Subtype.val : U → T) ⁻¹' (c i : Set T)).Nonempty := by
    refine ⟨⟨x, hxU⟩, ?_⟩
    exact c.strictMono.monotone (Fin.zero_le i) hx
  let c' : LTSeries {Z : IrreducibleCloseds T |
      ((Subtype.val : U → T) ⁻¹' (Z : Set T)).Nonempty} :=
    ⟨c.length, fun i => ⟨c i, hm i⟩, fun i => c.step i⟩
  have hc := (Order.LTSeries.length_le_krullDim (c'.map e.symm e.symm.strictMono)).trans hU
  have hc' : c.length ≤ d := by exact_mod_cast hc
  omega

variable {X : Scheme.{0}}

private theorem mono_comp_iso {C : Type*} [Category C] {A B D : C}
    (g : A ⟶ B) (e : B ≅ D) (hg : Mono g) : Mono (g ≫ e.hom) := by
  let : Mono g := hg
  infer_instance

private theorem mono_iso_inv_comp_Cohomology_EulerSupportDimension {C : Type*} [Category C] {A B D : C}
    (e : A ≅ B) (g : A ⟶ D) (hg : Mono g) : Mono (e.inv ≫ g) := by
  let : Mono g := hg
  infer_instance

theorem section_coefficient_regular (L : LineBundle X)
    (s : GlobalSections X L.sheaf) [Mono s] (U : X.Opens)
    (e : L.sheaf.restrict U.ι ≅ structureSheaf U.toScheme) :
    IsRegular (coefficient e (restrictSection U.ι s)) := by
  let g : PiExponentSeshadri.UnitEndomorphism.unit U.toScheme ⟶
      PiExponentSeshadri.UnitEndomorphism.unit U.toScheme := restrictSection U.ι s ≫ e.hom
  have hmap : Mono ((Scheme.Modules.restrictFunctor U.ι).map s) :=
    @Functor.map_mono _ _ _ _ (Scheme.Modules.restrictFunctor U.ι)
      inferInstance _ _ s ‹Mono s›
  have hrestrict : Mono (restrictSection U.ι s) :=
    mono_iso_inv_comp_Cohomology_EulerSupportDimension (C := U.toScheme.Modules) (Scheme.Modules.restrictUnitIso U.ι)
      ((Scheme.Modules.restrictFunctor U.ι).map s) hmap
  have : Mono g := mono_comp_iso (C := U.toScheme.Modules) (restrictSection U.ι s) e hrestrict
  exact PiExponentSeshadri.UnitEndomorphism.equation_regular g ⊤

theorem section_affine_coefficient_nonZeroDivisor (L : LineBundle X)
    (s : GlobalSections X L.sheaf) [Mono s] (U : X.affineOpens)
    (e : L.sheaf.restrict U.1.ι ≅ structureSheaf U.1.toScheme) :
    U.1.topIso.hom (coefficient e (restrictSection U.1.ι s)) ∈ (Γ(X, U))⁰ := by
  let f := U.1.topIso.commRingCatIsoToRingEquiv
  rw [← MulEquivClass.map_nonZeroDivisors f]
  exact Submonoid.mem_map.mpr ⟨_,
    isRegular_iff_mem_nonZeroDivisors.mp (section_coefficient_regular L s U.1 e), rfl⟩

theorem regular_sectionZero_dimension_le (L : LineBundle X)
    (s : GlobalSections X L.sheaf) [Mono s] (d : ℕ)
    (hdim : topologicalKrullDim X ≤ d + 1) :
    topologicalKrullDim (zeroIdeal L s).subscheme ≤ d := by
  let I := zeroIdeal L s
  apply dimension_le_of_local_bound d
  intro y
  obtain ⟨V, hxV, ⟨eV⟩⟩ := L.locallyRankOne (I.subschemeι y)
  obtain ⟨W, hW, hxW, hWV⟩ := exists_isAffineOpen_mem_and_subset hxV
  let U : X.affineOpens := ⟨W, hW⟩
  let e := restrictOpenFrame hWV eV
  let : IsOpenImmersion (I.subschemeCover.f U) := I.subschemeCover.map_prop U
  let f := I.subschemeCover.f U
  refine ⟨f.opensRange, ?_, ?_⟩
  · change y ∈ (I.subschemeCover.f U).opensRange
    rw [Scheme.IdealSheafData.opensRange_subschemeCover_map]
    exact hxW
  · have hr := section_affine_coefficient_nonZeroDivisor L s U e
    have hdrop := ringKrullDim_quotient_succ_le_of_nonZeroDivisor hr
    rw [← zeroIdeal_on_frame L s U e] at hdrop
    have hring : ringKrullDim Γ(X,U) ≤ d + 1 := by
      rw [← PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim]
      change topologicalKrullDim (Spec Γ(X,U)) ≤ d+1
      rw [← IsHomeomorph.topologicalKrullDim_eq _ U.2.isoSpec.hom.homeomorph.isHomeomorph]
      exact (topologicalKrullDim_subspace_le X U).trans hdim
    have hquot : ringKrullDim (Γ(X,U) ⧸ I.ideal U) ≤ d := by
      have hbound := hdrop.trans hring
      exact ENat.WithBot.add_le_add_one_right_iff.mp hbound
    have hsource : topologicalKrullDim (Spec (I.subschemeCover.X U)) ≤ d := by
      exact (PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim _).le.trans hquot
    change topologicalKrullDim f.opensRange.toScheme ≤ d
    exact (IsHomeomorph.topologicalKrullDim_eq _
      f.isoOpensRange.hom.homeomorph.isHomeomorph).symm.le.trans hsource

end
end PiExponent.NumericalAmpleness

end OAI
end

-- === MOD: OAI.NumberTheory.PiExponent.Geometry.CurveDegreeAdditivity ===
section
namespace OAI

namespace PiExponent.CurveDegree
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open PiExponentSeshadri.Geometry PiExponentSeshadri.Frames
open PiExponent.SectionZeroIdeal PiExponent.CartierPowerFrames
variable {X : Scheme.{0}}

public def FiniteLineCohomology (p : X ⟶ Spec (CommRingCat.of ℂ)) : Prop :=
  ∀ L : LineBundle X, ∀ n ≤ 1,
    let := Module.compHom (cohomology L.sheaf n) (baseScalars p)
    FiniteDimensional ℂ (cohomology L.sheaf n)

public def LineCohomologyTwoZero (X : Scheme.{0}) : Prop :=
  ∀ L : LineBundle X, Subsingleton (cohomology L.sheaf 2)

theorem section_tensor_euler_add [IsIntegral X]
    (p : X ⟶ Spec (CommRingCat.of ℂ)) [IsProper p]
    (hd : topologicalKrullDim X ≤ 1)
    (hfinite : FiniteLineCohomology p) (hH2 : LineCohomologyTwoZero X)
    (L M : LineBundle X) (s : GlobalSections X L.sheaf) (hs : s ≠ 0) :
    eulerCharacteristic p 1 (L.tensor M).sheaf - eulerCharacteristic p 1 M.sheaf =
      eulerCharacteristic p 1 L.sheaf - eulerCharacteristic p 1 (structureSheaf X) := by
  let hsMono : Mono s := L.mono_section s hs
  let I := zeroIdeal L s
  have hI : I ≠ ⊥ := zeroIdeal_ne_bot L s hs
  let φ := sectionMultiplyLeft L.sheaf M.sheaf s
  let : Mono (moduleTensorMap s (𝟙 M.sheaf)) := moduleTensorMap_mono s M
  let hφMono : Mono φ := mono_comp _ _
  have heqTensor : ∀ x : X, ∃ U : X.affineOpens, x ∈ U.1 ∧
      ∃ f : M.sheaf.restrict U.1.ι ≅ O U.1.toScheme,
      ∃ e : (L.tensor M).sheaf.restrict U.1.ι ≅ O U.1.toScheme,
        I.ideal U = Ideal.span {U.1.topIso.hom
          (endValue (f.inv ≫ (Scheme.Modules.restrictFunctor U.1.ι).map φ ≫ e.hom))} := by
    intro x
    obtain ⟨U, hx, ⟨e⟩, ⟨f⟩⟩ := common_affine_frames L M x
    refine ⟨U, hx, f, OAI.PiExponent.CartierPowerFrames.tensorFrame L.sheaf M.sheaf U.1 e f, ?_⟩
    exact (zeroIdeal_on_frame L s U e).trans
      (tensor_multiply_ideal L.sheaf M.sheaf s U e f).symm
  have heqSection : ∀ x : X, ∃ U : X.affineOpens, x ∈ U.1 ∧
      ∃ f : (L.pow 0).sheaf.restrict U.1.ι ≅ O U.1.toScheme,
      ∃ e : L.sheaf.restrict U.1.ι ≅ O U.1.toScheme,
        I.ideal U = Ideal.span {U.1.topIso.hom
          (endValue (f.inv ≫ (Scheme.Modules.restrictFunctor U.1.ι).map s ≫ e.hom))} := by
    intro x
    obtain ⟨U, hx, ⟨e⟩, ⟨f⟩⟩ := common_affine_frames L M x
    refine ⟨U, hx, Scheme.Modules.restrictUnitIso U.1.ι, e, ?_⟩
    simpa only [coefficient, restrictSection, Category.assoc] using! zeroIdeal_on_frame L s U e
  let : Subsingleton (cohomology M.sheaf 2) := hH2 M
  let : Subsingleton (cohomology (L.pow 0).sheaf 2) := hH2 (L.pow 0)
  have hTensor := @CartierDegreeLength.cartier_euler_difference_eq_sum_local_lengths
    X inferInstance p inferInstance hd M (L.tensor M) φ hφMono I hI heqTensor (hfinite M) (hfinite (L.tensor M))
  have hSection := @CartierDegreeLength.cartier_euler_difference_eq_sum_local_lengths
    X inferInstance p inferInstance hd (L.pow 0) L s hsMono I hI heqSection (hfinite (L.pow 0)) (hfinite L)
  exact hTensor.trans hSection.symm

theorem tensor_euler_add [IsIntegral X]
    (p : X ⟶ Spec (CommRingCat.of ℂ)) [IsProper p]
    (hd : topologicalKrullDim X ≤ 1) (H : LineBundle X) (hH : H.IsAmple)
    (hfinite : FiniteLineCohomology p) (hH2 : LineCohomologyTwoZero X)
    (L M : LineBundle X) :
    eulerCharacteristic p 1 (L.tensor M).sheaf - eulerCharacteristic p 1 M.sheaf =
      eulerCharacteristic p 1 L.sheaf - eulerCharacteristic p 1 (structureSheaf X) := by
  let : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian p
  let : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace p
  let : IsNoetherian X := ⟨⟩
  obtain ⟨A, ⟨t, ht⟩, ⟨u, hu⟩⟩ := exists_effective_twist H hH L
  have h₀ := section_tensor_euler_add p hd hfinite hH2 A L t ht
  have h₁ := section_tensor_euler_add p hd hfinite hH2 (A.tensor L) M u hu
  have h₂ := section_tensor_euler_add p hd hfinite hH2 A (L.tensor M) t ht
  have he := eulerCharacteristic_iso p (lineTensorAssoc A L M) 1
  change eulerCharacteristic p 1 ((A.tensor L).tensor M).sheaf =
    eulerCharacteristic p 1 (A.tensor (L.tensor M)).sheaf at he
  omega

theorem power_euler [IsIntegral X]
    (p : X ⟶ Spec (CommRingCat.of ℂ)) [IsProper p]
    (hd : topologicalKrullDim X ≤ 1) (H : LineBundle X) (hH : H.IsAmple)
    (hfinite : FiniteLineCohomology p) (hH2 : LineCohomologyTwoZero X)
    (L : LineBundle X) (n : ℕ) :
    eulerCharacteristic p 1 (L.pow n).sheaf - eulerCharacteristic p 1 (structureSheaf X) =
      (n : ℤ) * (eulerCharacteristic p 1 L.sheaf - eulerCharacteristic p 1 (structureSheaf X)) := by
  induction n with
  | zero => simp [LineBundle.pow, modulePow, structureSheaf]
  | succ n ih =>
    have he := tensor_euler_add p hd H hH hfinite hH2 L (L.pow n)
    change eulerCharacteristic p 1 (L.pow (n+1)).sheaf -
      eulerCharacteristic p 1 (L.pow n).sheaf = _ at he
    push_cast
    nlinarith

theorem inverse_euler [IsIntegral X]
    (p : X ⟶ Spec (CommRingCat.of ℂ)) [IsProper p]
    (hd : topologicalKrullDim X ≤ 1) (H : LineBundle X) (hH : H.IsAmple)
    (hfinite : FiniteLineCohomology p) (hH2 : LineCohomologyTwoZero X)
    (L : LineBundle X) :
    eulerCharacteristic p 1 L.inverse.sheaf - eulerCharacteristic p 1 (structureSheaf X) =
      -(eulerCharacteristic p 1 L.sheaf - eulerCharacteristic p 1 (structureSheaf X)) := by
  have h := tensor_euler_add p hd H hH hfinite hH2 L L.inverse
  have he := eulerCharacteristic_iso p (lineTensorInverseIso L) 1
  change eulerCharacteristic p 1 (L.tensor L.inverse).sheaf =
    eulerCharacteristic p 1 (structureSheaf X) at he
  omega

end
end PiExponent.CurveDegree

namespace PiExponent.NumericalAmpleness
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open PiExponentSeshadri.Geometry
variable {X : Scheme.{0}}

theorem curveDegree_tensor (p : X ⟶ Spec (CommRingCat.of ℂ)) [IsProper p]
    (H : LineBundle X) (hH : H.IsAmple) (L M : LineBundle X) (C : IntegralCurve X)
    (hfinite : CurveDegree.FiniteLineCohomology (C.embedding ≫ p))
    (hH2 : CurveDegree.LineCohomologyTwoZero C.scheme) :
    curveDegree p (L.tensor M) C = curveDegree p L C + curveDegree p M C := by
  have he := CurveDegree.tensor_euler_add (C.embedding ≫ p) C.dimension.le
    (H.pullback C.embedding) (LineBundle.IsAmple.pullback_closedImmersion H hH C.embedding)
    hfinite hH2 (L.pullback C.embedding) (M.pullback C.embedding)
  have hi := eulerCharacteristic_iso (C.embedding ≫ p)
    (PiExponentSeshadri.PullbackTensor.iso C.embedding L M) 1
  unfold curveDegree
  rw [hi]
  change _ - _ = (_ - _) + (_ - _)
  dsimp only [LineBundle.pullback, LineBundle.tensor] at he ⊢
  omega

theorem curveDegree_pow (p : X ⟶ Spec (CommRingCat.of ℂ)) [IsProper p]
    (H : LineBundle X) (hH : H.IsAmple) (L : LineBundle X) (C : IntegralCurve X)
    (hfinite : CurveDegree.FiniteLineCohomology (C.embedding ≫ p))
    (hH2 : CurveDegree.LineCohomologyTwoZero C.scheme) (n : ℕ) :
    curveDegree p (L.pow n) C = (n : ℤ) * curveDegree p L C := by
  have hi := eulerCharacteristic_iso (C.embedding ≫ p)
    (PiExponentSeshadri.PullbackTensor.powIso C.embedding L n) 1
  unfold curveDegree
  rw [hi]
  exact CurveDegree.power_euler (C.embedding ≫ p) C.dimension.le
    (H.pullback C.embedding) (LineBundle.IsAmple.pullback_closedImmersion H hH C.embedding)
    hfinite hH2 (L.pullback C.embedding) n

theorem curveDegree_iso (p : X ⟶ Spec (CommRingCat.of ℂ))
    (L M : LineBundle X) (C : IntegralCurve X) (e : L.sheaf ≅ M.sheaf) :
    curveDegree p L C = curveDegree p M C := by
  unfold curveDegree
  rw [eulerCharacteristic_iso (C.embedding ≫ p)
    ((Scheme.Modules.pullback C.embedding).mapIso e) 1]

theorem curveDegree_inverse (p : X ⟶ Spec (CommRingCat.of ℂ)) [IsProper p]
    (H : LineBundle X) (hH : H.IsAmple) (L : LineBundle X) (C : IntegralCurve X)
    (hfinite : CurveDegree.FiniteLineCohomology (C.embedding ≫ p))
    (hH2 : CurveDegree.LineCohomologyTwoZero C.scheme) :
    curveDegree p L.inverse C = -curveDegree p L C := by
  have h := curveDegree_tensor p H hH L L.inverse C hfinite hH2
  have hi := eulerCharacteristic_iso (C.embedding ≫ p)
    (((Scheme.Modules.pullback C.embedding).mapIso (lineTensorInverseIso L)) ≪≫
      PiExponentSeshadri.Geometry.pullbackUnitIso C.embedding) 1
  change eulerCharacteristic (C.embedding ≫ p) 1
    ((Scheme.Modules.pullback C.embedding).obj (L.tensor L.inverse).sheaf) =
      eulerCharacteristic (C.embedding ≫ p) 1 (structureSheaf C.scheme) at hi
  have hz : curveDegree p (L.tensor L.inverse) C = 0 := by
    unfold curveDegree
    rw [hi]
    exact sub_self _
  omega

theorem curveDegree_eq_rat_of_power_iso
    (p : X ⟶ Spec (CommRingCat.of ℂ)) [IsProper p]
    (H : LineBundle X) (hH : H.IsAmple) (L A B : LineBundle X) (C : IntegralCurve X)
    (hfinite : CurveDegree.FiniteLineCohomology (C.embedding ≫ p))
    (hH2 : CurveDegree.LineCohomologyTwoZero C.scheme)
    (n a b : ℕ) (hn : 0 < n)
    (e : (L.pow n).sheaf ≅ ((A.pow a).tensor (B.inverse.pow b)).sheaf) :
    (curveDegree p L C : ℚ) =
      ((a : ℚ) / n) * (curveDegree p A C : ℚ) -
        ((b : ℚ) / n) * (curveDegree p B C : ℚ) := by
  have hd := curveDegree_iso p (L.pow n) ((A.pow a).tensor (B.inverse.pow b)) C e
  rw [curveDegree_pow p H hH L C hfinite hH2 n,
    curveDegree_tensor p H hH (A.pow a) (B.inverse.pow b) C hfinite hH2,
    curveDegree_pow p H hH A C hfinite hH2 a,
    curveDegree_pow p H hH B.inverse C hfinite hH2 b,
    curveDegree_inverse p H hH B C hfinite hH2] at hd
  have hq := congrArg (fun z : ℤ => (z : ℚ)) hd
  push_cast at hq
  have hnq : (n : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
  calc
    (curveDegree p L C : ℚ) =
        ((a : ℚ) * (curveDegree p A C : ℚ) - (b : ℚ) * (curveDegree p B C : ℚ)) / n :=
      (eq_div_iff hnq).mpr (by nlinarith [hq])
    _ = _ := by ring

end
end PiExponent.NumericalAmpleness

end OAI
end

-- === MOD: OAI.NumberTheory.PiExponent.Geometry.SectionCartierPower ===
section
namespace OAI

namespace PiExponent.NumericalAmpleness
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open PiExponentSeshadri.Geometry PiExponentSeshadri.Frames
open PiExponent.SectionZeroIdeal PiExponent.CartierPowerFrames
variable {X : Scheme.{0}}

theorem sectionZero_dimension_succ_le [IsIntegral X] (L : LineBundle X)
    (s : GlobalSections X L.sheaf) (hs : s ≠ 0)
    [Nonempty (zeroIdeal L s).subscheme] :
    topologicalKrullDim (zeroIdeal L s).subscheme + 1 ≤ topologicalKrullDim X :=
  proper_closed_subscheme_dimension_succ_le (zeroIdeal L s).subschemeι
    (zeroIdeal_not_surjective L s hs)

theorem cartierPower_zeroIdeal_frames (L : LineBundle X) (s : GlobalSections X L.sheaf)
    (n : ℕ) : ∀ x : X, ∃ U : X.affineOpens, x ∈ U.1 ∧
      ∃ e : (L.pow n).sheaf.restrict U.1.ι ≅ O U.1.toScheme,
      ∃ e' : (L.pow (n+1)).sheaf.restrict U.1.ι ≅ O U.1.toScheme,
        (zeroIdeal L s).ideal U = Ideal.span {U.1.topIso.hom
          (endValue (e.inv ≫ (Scheme.Modules.restrictFunctor U.1.ι).map
            (cartierPowerMultiply L s n) ≫ e'.hom))} := by
  intro x
  obtain ⟨V,hxV,⟨eV⟩⟩ := L.locallyRankOne x
  obtain ⟨U,hU,hxU,hUV⟩ := exists_isAffineOpen_mem_and_subset hxV
  let e := restrictOpenFrame hUV eV
  refine ⟨⟨U,hU⟩,hxU,modulePowFrame U e n,modulePowFrame U e (n+1),?_⟩
  exact (zeroIdeal_on_frame L s ⟨U, hU⟩ e).trans
    (cartierPowerMultiply_ideal L s n ⟨U, hU⟩ e).symm

theorem cartierPower_restriction_shortExact [IsIntegral X]
    (p : X ⟶ Spec (CommRingCat.of ℂ)) (L : LineBundle X)
    (s : GlobalSections X L.sheaf) (hs : s ≠ 0) (n : ℕ) :
    ∃ hz : cartierPowerMultiply L s n ≫
        PiExponentSeshadri.LineClosedUnit.map (zeroIdeal L s).subschemeι (L.pow (n+1)) = 0,
      (ShortComplex.mk (cartierPowerMultiply L s n)
        (PiExponentSeshadri.LineClosedUnit.map (zeroIdeal L s).subschemeι (L.pow (n+1))) hz).ShortExact := by
  exact @PiExponentSeshadri.CartierSequence.exact X p (L.pow n) (L.pow (n+1))
    (cartierPowerMultiply L s n) (cartierPowerMultiply_mono L s hs n)
    (zeroIdeal L s) (cartierPower_zeroIdeal_frames L s n)

public def cartierPowerQuotientIso [IsIntegral X]
    (p : X ⟶ Spec (CommRingCat.of ℂ)) (L : LineBundle X)
    (s : GlobalSections X L.sheaf) (hs : s ≠ 0) (n : ℕ) :
    cartierPowerQuotient L s n ≅
      (Scheme.Modules.pushforward (zeroIdeal L s).subschemeι).obj
        ((Scheme.Modules.pullback (zeroIdeal L s).subschemeι).obj (L.pow (n+1)).sheaf) := by
  let h := cartierPower_restriction_shortExact p L s hs n
  let hz := h.choose
  have hS := h.choose_spec
  letI := hS.epi_g
  exact (colimit.isColimit _).coconePointUniqueUpToIso hS.exact.gIsCokernel

theorem cartierPower_euler_difference [IsIntegral X]
    (p : X ⟶ Spec (CommRingCat.of ℂ)) (L : LineBundle X)
    (s : GlobalSections X L.sheaf) (hs : s ≠ 0) (n d : ℕ)
    (hfiniteM : ∀ q ≤ d, letI := Module.compHom (cohomology (L.pow n).sheaf q) (baseScalars p)
      FiniteDimensional ℂ (cohomology (L.pow n).sheaf q))
    (hfiniteN : ∀ q ≤ d, letI := Module.compHom (cohomology (L.pow (n+1)).sheaf q) (baseScalars p)
      FiniteDimensional ℂ (cohomology (L.pow (n+1)).sheaf q))
    (hfiniteRestricted : ∀ q ≤ d,
      letI := Module.compHom
        (cohomology ((Scheme.Modules.pullback (zeroIdeal L s).subschemeι).obj (L.pow (n+1)).sheaf) q)
        (baseScalars ((zeroIdeal L s).subschemeι ≫ p))
      FiniteDimensional ℂ
        (cohomology ((Scheme.Modules.pullback (zeroIdeal L s).subschemeι).obj (L.pow (n+1)).sheaf) q))
    (hzeroM : ∀ z : cohomology (L.pow n).sheaf (d+1), z = 0)
    (hzeroRestricted : ∀ z :
      cohomology ((Scheme.Modules.pullback (zeroIdeal L s).subschemeι).obj (L.pow (n+1)).sheaf) d, z = 0) :
    eulerCharacteristic p d (L.pow (n+1)).sheaf - eulerCharacteristic p d (L.pow n).sheaf =
      eulerCharacteristic ((zeroIdeal L s).subschemeι ≫ p) (d-1)
        ((Scheme.Modules.pullback (zeroIdeal L s).subschemeι).obj (L.pow (n+1)).sheaf) := by
  exact @cartier_euler_difference X p (L.pow n) (L.pow (n+1))
    (cartierPowerMultiply L s n) (cartierPowerMultiply_mono L s hs n) (zeroIdeal L s) (cartierPower_zeroIdeal_frames L s n) d hfiniteM hfiniteN
    hfiniteRestricted hzeroM hzeroRestricted

end
end PiExponent.NumericalAmpleness

end OAI
end

-- === MOD: OAI.NumberTheory.PiExponent.Geometry.SectionCartierRegular ===
section
namespace OAI

namespace PiExponent.NumericalAmpleness
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open PiExponentSeshadri.Geometry
open PiExponent.SectionZeroIdeal
variable {X : Scheme.{0}}

private lemma mono_iso_inv_comp_Geometry_SectionCartierRegular {C : Type*} [Category C] {A B D : C}
    (e : A ≅ B) (f : A ⟶ D) [Mono f] : Mono (e.inv ≫ f) := inferInstance

theorem cartierPowerMultiply_mono_of_mono (L : LineBundle X)
    (s : GlobalSections X L.sheaf) [Mono s] (n : ℕ) :
    Mono (cartierPowerMultiply L s n) := by
  have hm : Mono (moduleTensorMap s (𝟙 (modulePow X L.sheaf n))) :=
    moduleTensorMap_mono s (L.pow n)
  exact @mono_iso_inv_comp_Geometry_SectionCartierRegular X.Modules _ _ _ _
    (moduleTensorUnit (modulePow X L.sheaf n)) _ hm

theorem regular_cartierPower_restriction_shortExact
    (p : X ⟶ Spec (CommRingCat.of ℂ)) (L : LineBundle X)
    (s : GlobalSections X L.sheaf) [Mono s] (n : ℕ) :
    ∃ hz : cartierPowerMultiply L s n ≫
        PiExponentSeshadri.LineClosedUnit.map (zeroIdeal L s).subschemeι (L.pow (n+1)) = 0,
      (ShortComplex.mk (cartierPowerMultiply L s n)
        (PiExponentSeshadri.LineClosedUnit.map (zeroIdeal L s).subschemeι (L.pow (n+1))) hz).ShortExact := by
  exact @PiExponentSeshadri.CartierSequence.exact X p (L.pow n) (L.pow (n+1))
    (cartierPowerMultiply L s n) (cartierPowerMultiply_mono_of_mono L s n)
    (zeroIdeal L s) (cartierPower_zeroIdeal_frames L s n)

public def regular_cartierPowerQuotientIso
    (p : X ⟶ Spec (CommRingCat.of ℂ)) (L : LineBundle X)
    (s : GlobalSections X L.sheaf) [Mono s] (n : ℕ) :
    cartierPowerQuotient L s n ≅
      (Scheme.Modules.pushforward (zeroIdeal L s).subschemeι).obj
        ((Scheme.Modules.pullback (zeroIdeal L s).subschemeι).obj (L.pow (n+1)).sheaf) := by
  let h := regular_cartierPower_restriction_shortExact p L s n
  let hz := h.choose
  have hS := h.choose_spec
  letI := hS.epi_g
  exact (colimit.isColimit _).coconePointUniqueUpToIso hS.exact.gIsCokernel

theorem regular_cartierPower_euler_difference
    (p : X ⟶ Spec (CommRingCat.of ℂ)) (L : LineBundle X)
    (s : GlobalSections X L.sheaf) [Mono s] (n d : ℕ)
    (hfiniteM : ∀ q ≤ d, letI := Module.compHom (cohomology (L.pow n).sheaf q) (baseScalars p)
      FiniteDimensional ℂ (cohomology (L.pow n).sheaf q))
    (hfiniteN : ∀ q ≤ d, letI := Module.compHom (cohomology (L.pow (n+1)).sheaf q) (baseScalars p)
      FiniteDimensional ℂ (cohomology (L.pow (n+1)).sheaf q))
    (hfiniteRestricted : ∀ q ≤ d,
      letI := Module.compHom
        (cohomology ((Scheme.Modules.pullback (zeroIdeal L s).subschemeι).obj (L.pow (n+1)).sheaf) q)
        (baseScalars ((zeroIdeal L s).subschemeι ≫ p))
      FiniteDimensional ℂ
        (cohomology ((Scheme.Modules.pullback (zeroIdeal L s).subschemeι).obj (L.pow (n+1)).sheaf) q))
    (hzeroM : ∀ z : cohomology (L.pow n).sheaf (d+1), z = 0)
    (hzeroRestricted : ∀ z :
      cohomology ((Scheme.Modules.pullback (zeroIdeal L s).subschemeι).obj (L.pow (n+1)).sheaf) d, z = 0) :
    eulerCharacteristic p d (L.pow (n+1)).sheaf - eulerCharacteristic p d (L.pow n).sheaf =
      eulerCharacteristic ((zeroIdeal L s).subschemeι ≫ p) (d-1)
        ((Scheme.Modules.pullback (zeroIdeal L s).subschemeι).obj (L.pow (n+1)).sheaf) := by
  exact @cartier_euler_difference X p (L.pow n) (L.pow (n+1))
    (cartierPowerMultiply L s n) (cartierPowerMultiply_mono_of_mono L s n) (zeroIdeal L s) (cartierPower_zeroIdeal_frames L s n) d hfiniteM hfiniteN
    hfiniteRestricted hzeroM hzeroRestricted

end
end PiExponent.NumericalAmpleness

end OAI
end

-- === MOD: OAI.NumberTheory.PiExponent.Cohomology.CartierMixedEuler ===
section
namespace OAI

namespace PiExponent.NumericalAmpleness
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open PiExponentSeshadri.Geometry PiExponentSeshadri.Frames
open PiExponent.SectionZeroIdeal PiExponent.CartierPowerFrames
variable {X : Scheme.{0}}

private lemma framed_map {C : Type*} [Category C] {A B P Q T O : C}
    (r : A ≅ P) (r' : B ≅ Q) (e : P ≅ T) (e' : Q ≅ T) (u : T ≅ O)
    (m : A ⟶ B) (p : P ⟶ Q) (b : T ⟶ T) (a : O ⟶ O)
    (hn : m ≫ r'.hom = r.hom ≫ p) (ht : p ≫ e'.hom = e.hom ≫ b)
    (hs : b ≫ u.hom = u.hom ≫ a) :
    (r ≪≫ e ≪≫ u).inv ≫ m ≫ (r' ≪≫ e' ≪≫ u).hom = a := by
  simp only [Iso.trans_hom, Iso.trans_inv, Category.assoc]
  rw [← Category.assoc m r'.hom, hn]
  simp only [Category.assoc]
  rw [← Category.assoc p e'.hom, ht]
  simp only [Category.assoc]
  rw [hs]
  simp

lemma tensorMap_framed (A B M : X.Modules) (φ : A ⟶ B) (U : X.Opens)
    (e : A.restrict U.ι ≅ O U.toScheme)
    (e' : B.restrict U.ι ≅ O U.toScheme)
    (f : M.restrict U.ι ≅ O U.toScheme) :
    (OAI.PiExponent.CartierPowerFrames.tensorFrame A M U e f).inv ≫
      (Scheme.Modules.restrictFunctor U.ι).map (moduleTensorMap φ (𝟙 M)) ≫
        (OAI.PiExponent.CartierPowerFrames.tensorFrame B M U e' f).hom =
      e.inv ≫ (Scheme.Modules.restrictFunctor U.ι).map φ ≫ e'.hom := by
  let F := Scheme.Modules.restrictFunctor U.ι
  let R := moduleTensorRestrict U A M
  let R' := moduleTensorRestrict U B M
  let E := moduleTensorIso e f
  let E' := moduleTensorIso e' f
  let T := moduleTensorUnit (O U.toScheme)
  let c := e.inv ≫ F.map φ ≫ e'.hom
  let p := moduleTensorMap (F.map φ) (𝟙 (M.restrict U.ι))
  have he : F.map φ ≫ e'.hom = e.hom ≫ c := by
    simp [c]
  have hn : F.map (moduleTensorMap φ (𝟙 M)) ≫ R'.hom = R.hom ≫ p :=
    (moduleTensorRestrict_natural U φ (𝟙 M)).trans
      (congrArg (fun q => R.hom ≫ moduleTensorMap (F.map φ) q) (F.map_id M))
  have h₁ := (moduleTensorMap_comp (F.map φ) e'.hom (𝟙 (M.restrict U.ι)) f.hom).symm.trans
    (congrArg (moduleTensorMap (F.map φ ≫ e'.hom)) (Category.id_comp f.hom))
  have h₂ := (moduleTensorMap_comp e.hom c f.hom (𝟙 (O U.toScheme))).symm.trans
    (congrArg (moduleTensorMap (e.hom ≫ c)) (Category.comp_id f.hom))
  have ht : p ≫ E'.hom = E.hom ≫ moduleTensorMap c (𝟙 (O U.toScheme)) :=
    h₁.trans ((congrArg (fun q : F.obj A ⟶ O U.toScheme => moduleTensorMap q f.hom)
      he).trans h₂.symm)
  have hs : moduleTensorMap c (𝟙 (O U.toScheme)) ≫ T.hom = T.hom ≫ c :=
    (moduleTensorUnit_scalar (X := U.toScheme) c (𝟙 (O U.toScheme))).trans
      (congrArg (fun q => T.hom ≫ q) (Category.comp_id c))
  simpa only [OAI.PiExponent.CartierPowerFrames.tensorFrame] using!
    framed_map R R' E E' T (F.map (moduleTensorMap φ (𝟙 M))) p _ c hn ht hs

public def mixedCartierPowerMultiply (L M : LineBundle X)
    (s : GlobalSections X L.sheaf) (n : ℕ) :
    ((L.pow n).tensor M).sheaf ⟶ ((L.pow (n+1)).tensor M).sheaf :=
  moduleTensorMap (cartierPowerMultiply L s n) (𝟙 M.sheaf)

theorem mixedCartierPowerMultiply_mono (L M : LineBundle X)
    (s : GlobalSections X L.sheaf) [Mono s] (n : ℕ) :
    Mono (mixedCartierPowerMultiply L M s n) := by
  let := cartierPowerMultiply_mono_of_mono L s n
  exact moduleTensorMap_mono (cartierPowerMultiply L s n) M

theorem mixedCartierPower_zeroIdeal_frames (L M : LineBundle X)
    (s : GlobalSections X L.sheaf) (n : ℕ) :
    ∀ x : X, ∃ U : X.affineOpens, x ∈ U.1 ∧
      ∃ e : ((L.pow n).tensor M).sheaf.restrict U.1.ι ≅ O U.1.toScheme,
      ∃ e' : ((L.pow (n+1)).tensor M).sheaf.restrict U.1.ι ≅ O U.1.toScheme,
        (zeroIdeal L s).ideal U = Ideal.span {U.1.topIso.hom
          (endValue (e.inv ≫ (Scheme.Modules.restrictFunctor U.1.ι).map
            (mixedCartierPowerMultiply L M s n) ≫ e'.hom))} := by
  intro x
  obtain ⟨U, hx, ⟨e⟩, ⟨f⟩⟩ := common_affine_frames L M x
  refine ⟨U, hx,
    OAI.PiExponent.CartierPowerFrames.tensorFrame (L.pow n).sheaf M.sheaf U.1 (modulePowFrame U.1 e n) f,
    OAI.PiExponent.CartierPowerFrames.tensorFrame (L.pow (n+1)).sheaf M.sheaf U.1 (modulePowFrame U.1 e (n+1)) f, ?_⟩
  simp only [mixedCartierPowerMultiply]
  have hframe := tensorMap_framed (L.pow n).sheaf (L.pow (n+1)).sheaf M.sheaf
    (cartierPowerMultiply L s n) U.1 (modulePowFrame U.1 e n)
    (modulePowFrame U.1 e (n+1)) f
  exact ((zeroIdeal_on_frame L s U e).trans (cartierPowerMultiply_ideal L s n U e).symm).trans
    (congrArg (fun g : O U.1.toScheme ⟶ O U.1.toScheme =>
      Ideal.span {U.1.topIso.hom (endValue g)}) hframe.symm)

theorem regular_mixedCartierPower_restriction_shortExact
    (p : X ⟶ Spec (CommRingCat.of ℂ)) (L M : LineBundle X)
    (s : GlobalSections X L.sheaf) [Mono s] (n : ℕ) :
    ∃ hz : mixedCartierPowerMultiply L M s n ≫
        PiExponentSeshadri.LineClosedUnit.map (zeroIdeal L s).subschemeι ((L.pow (n+1)).tensor M) = 0,
      (ShortComplex.mk (mixedCartierPowerMultiply L M s n)
        (PiExponentSeshadri.LineClosedUnit.map (zeroIdeal L s).subschemeι
          ((L.pow (n+1)).tensor M)) hz).ShortExact := by
  let := mixedCartierPowerMultiply_mono L M s n
  exact PiExponentSeshadri.CartierSequence.exact p ((L.pow n).tensor M) ((L.pow (n+1)).tensor M)
    (mixedCartierPowerMultiply L M s n) (zeroIdeal L s)
    (mixedCartierPower_zeroIdeal_frames L M s n)

theorem regular_mixedCartierPower_euler_difference_same_truncation
    (p : X ⟶ Spec (CommRingCat.of ℂ)) (L M : LineBundle X)
    (s : GlobalSections X L.sheaf) [Mono s] (n d : ℕ)
    (hfiniteSource : ∀ q ≤ d,
      letI := Module.compHom (cohomology ((L.pow n).tensor M).sheaf q) (baseScalars p)
      FiniteDimensional ℂ (cohomology ((L.pow n).tensor M).sheaf q))
    (hfiniteTarget : ∀ q ≤ d,
      letI := Module.compHom (cohomology ((L.pow (n+1)).tensor M).sheaf q) (baseScalars p)
      FiniteDimensional ℂ (cohomology ((L.pow (n+1)).tensor M).sheaf q))
    (hfiniteRestricted : ∀ q ≤ d,
      letI := Module.compHom
        (cohomology ((Scheme.Modules.pullback (zeroIdeal L s).subschemeι).obj
          ((L.pow (n+1)).tensor M).sheaf) q)
        (baseScalars ((zeroIdeal L s).subschemeι ≫ p))
      FiniteDimensional ℂ
        (cohomology ((Scheme.Modules.pullback (zeroIdeal L s).subschemeι).obj
          ((L.pow (n+1)).tensor M).sheaf) q))
    (hzeroSource : ∀ z : cohomology ((L.pow n).tensor M).sheaf (d+1), z = 0) :
    eulerCharacteristic p d ((L.pow (n+1)).tensor M).sheaf -
        eulerCharacteristic p d ((L.pow n).tensor M).sheaf =
      eulerCharacteristic ((zeroIdeal L s).subschemeι ≫ p) d
        ((Scheme.Modules.pullback (zeroIdeal L s).subschemeι).obj
          ((L.pow (n+1)).tensor M).sheaf) := by
  obtain ⟨hz, hS⟩ := regular_mixedCartierPower_restriction_shortExact p L M s n
  let I := zeroIdeal L s
  let N := ((L.pow (n+1)).tensor M).sheaf
  let R := (Scheme.Modules.pullback I.subschemeι).obj N
  let : Subsingleton (cohomology ((L.pow n).tensor M).sheaf (d+1)) :=
    ⟨fun a b => (hzeroSource a).trans (hzeroSource b).symm⟩
  have hfinitePushforward (q : ℕ) (hq : q ≤ d) :
      letI := Module.compHom
        (cohomology ((Scheme.Modules.pushforward I.subschemeι).obj R) q) (baseScalars p)
      FiniteDimensional ℂ
        (cohomology ((Scheme.Modules.pushforward I.subschemeι).obj R) q) := by
    let := Module.compHom (cohomology R q) (baseScalars (I.subschemeι ≫ p))
    let := Module.compHom
      (cohomology ((Scheme.Modules.pushforward I.subschemeι).obj R) q) (baseScalars p)
    let := hfiniteRestricted q hq
    let e := PiExponent.ClosedImmersionSerreTransfer.cohomologyLinearEquiv I.subschemeι p R q
    exact FiniteDimensional.of_surjective e.toLinearMap e.surjective
  have hEuler := eulerCharacteristic_add p hS d hfiniteSource hfiniteTarget hfinitePushforward
  change eulerCharacteristic p d N =
    eulerCharacteristic p d ((L.pow n).tensor M).sheaf +
      eulerCharacteristic p d ((Scheme.Modules.pushforward I.subschemeι).obj R) at hEuler
  rw [PiExponent.ClosedImmersionSerreTransfer.euler_pushforward] at hEuler
  exact sub_eq_iff_eq_add.mpr (by simpa only [add_comm] using hEuler)

theorem regular_mixedCartierPower_euler_difference
    (p : X ⟶ Spec (CommRingCat.of ℂ)) (L M : LineBundle X)
    (s : GlobalSections X L.sheaf) [Mono s] (n d : ℕ)
    (hfiniteSource : ∀ q ≤ d,
      letI := Module.compHom (cohomology ((L.pow n).tensor M).sheaf q) (baseScalars p)
      FiniteDimensional ℂ (cohomology ((L.pow n).tensor M).sheaf q))
    (hfiniteTarget : ∀ q ≤ d,
      letI := Module.compHom (cohomology ((L.pow (n+1)).tensor M).sheaf q) (baseScalars p)
      FiniteDimensional ℂ (cohomology ((L.pow (n+1)).tensor M).sheaf q))
    (hfiniteRestricted : ∀ q ≤ d,
      letI := Module.compHom
        (cohomology ((Scheme.Modules.pullback (zeroIdeal L s).subschemeι).obj
          ((L.pow (n+1)).tensor M).sheaf) q)
        (baseScalars ((zeroIdeal L s).subschemeι ≫ p))
      FiniteDimensional ℂ
        (cohomology ((Scheme.Modules.pullback (zeroIdeal L s).subschemeι).obj
          ((L.pow (n+1)).tensor M).sheaf) q))
    (hzeroSource : ∀ z : cohomology ((L.pow n).tensor M).sheaf (d+1), z = 0)
    (hzeroRestricted : ∀ z :
      cohomology ((Scheme.Modules.pullback (zeroIdeal L s).subschemeι).obj
        ((L.pow (n+1)).tensor M).sheaf) d, z = 0) :
    eulerCharacteristic p d ((L.pow (n+1)).tensor M).sheaf -
        eulerCharacteristic p d ((L.pow n).tensor M).sheaf =
      eulerCharacteristic ((zeroIdeal L s).subschemeι ≫ p) (d-1)
        ((Scheme.Modules.pullback (zeroIdeal L s).subschemeι).obj
          ((L.pow (n+1)).tensor M).sheaf) := by
  let := mixedCartierPowerMultiply_mono L M s n
  exact cartier_euler_difference p ((L.pow n).tensor M) ((L.pow (n+1)).tensor M)
    (mixedCartierPowerMultiply L M s n) (zeroIdeal L s)
    (mixedCartierPower_zeroIdeal_frames L M s n) d hfiniteSource hfiniteTarget
    hfiniteRestricted hzeroSource hzeroRestricted

end
end PiExponent.NumericalAmpleness

end OAI
end

-- === MOD: OAI.NumberTheory.PiExponent.Cohomology.LineCohomologyDimension ===
section
namespace OAI

namespace PiExponent.NumericalAmpleness
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open PiExponentSeshadri.Geometry
open PiExponent.SectionZeroIdeal

theorem lineBundle_cohomology_zero_of_dimension_le (d : ℕ) :
    ∀ {X : Scheme.{0}} (p : X ⟶ Spec (CommRingCat.of ℂ)) [IsProper p]
      (H : LineBundle X), H.IsAmple → ∀ (M : LineBundle X),
      topologicalKrullDim X ≤ d → ∀ q : ℕ, d < q →
      ∀ z : cohomology M.sheaf q, z = 0 := by
  induction d with
  | zero =>
    intro X p hp H hH M hdim q hq
    let : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian p
    let : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace p
    let : IsNoetherian X := {}
    let : Finite X := finite_of_dim_le_zero hdim
    let : IsAffine X := proper_finite_scheme_isAffine p
    let := PiExponent.GeometrySupport.LineBundleCoherent.lineBundle_isFinitePresentation M
    let : M.sheaf.IsQuasicoherent :=
      (SheafOfModules.IsFinitePresentation.exists_quasicoherentData M.sheaf).choose.isQuasicoherent
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hq)
    exact PiExponentSeshadri.AffineSchemeCohomology.affine_ext_zero X M.sheaf k
  | succ d ih =>
    intro X p hp H hH M hdim q hq
    let : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian p
    let : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace p
    let : IsNoetherian X := {}
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : q ≠ 0)
    have hk : d < k := by omega
    obtain ⟨N,hN⟩ := GeneratorsSectionCover.ample_eventual_fin_section_cover H hH
    let a := N+1
    obtain ⟨l,t,ht⟩ := hN a (by omega)
    let A := H.pow a
    have hA : A.IsAmple := hH.pow a (by omega)
    obtain ⟨s,hs⟩ := exists_mono_section_of_finite_cover p A t ht
    let : Mono s := hs
    let i := (zeroIdeal A s).subschemeι
    have hdimD : topologicalKrullDim (zeroIdeal A s).subscheme ≤ d :=
      regular_sectionZero_dimension_le A s d (by simpa only [Nat.cast_add,Nat.cast_one] using hdim)
    let F : ℕ → X.Modules := fun n => ((A.pow n).tensor M).sheaf
    let Q : ℕ → X.Modules := fun n => (Scheme.Modules.pushforward i).obj
      ((Scheme.Modules.pullback i).obj ((A.pow (n+1)).tensor M).sheaf)
    have hQ (n j : ℕ) (hj : d < j) : ∀ z : cohomology (Q n) j, z = 0 := by
      have hD := ih (i ≫ p) (H.pullback i) (hH.pullback_closedImmersion H i)
        ((((A.pow (n+1)).tensor M).pullback i)) hdimD j hj
      let e := ClosedImmersionSerreTransfer.cohomologyLinearEquiv i p
        ((Scheme.Modules.pullback i).obj ((A.pow (n+1)).tensor M).sheaf) j
      intro z
      obtain ⟨w,rfl⟩ := e.surjective z
      exact (congrArg e (hD w)).trans e.map_zero
    have hstep (n : ℕ) : Function.Bijective
        (cohomologyMap p (mixedCartierPowerMultiply A M s n) (k+1)) := by
      obtain ⟨hz,hS⟩ := regular_mixedCartierPower_restriction_shortExact p A M s n
      exact cohomologyMap_bijective_of_quotient_vanishing p _ hS k
        (hQ n k hk) (hQ n (k+1) (by omega))
    let := PiExponent.GeometrySupport.LineBundleCoherent.lineBundle_isFinitePresentation M
    obtain ⟨K,hK⟩ := GeometrySupport.NoetherianAmpleSerreVanishing.ample_serre_tensor_vanishing
      p A hA M.sheaf
    have hzeroK : ∀ z : cohomology (F K) (k+1), z = 0 :=
      GeometrySupport.SerrePowerDescent.ext_zero_of_iso
        (moduleTensorComm M.sheaf (A.pow K).sheaf) (k+1) (hK K le_rfl (k+1) (by omega))
    have hback : ∀ n : ℕ, (∀ z : cohomology (F n) (k+1), z = 0) →
        ∀ z : cohomology (F 0) (k+1), z = 0 := by
      intro n
      induction n with
      | zero => exact fun h => h
      | succ n ihn =>
        intro hn
        apply ihn
        intro z
        apply (hstep n).injective
        rw [map_zero]
        exact hn _
    exact GeometrySupport.SerrePowerDescent.ext_zero_of_iso (moduleTensorUnit M.sheaf)
      (k+1) (hback K hzeroK)

end
end PiExponent.NumericalAmpleness

end OAI
end

-- === MOD: OAI.NumberTheory.PiExponent.Ampleness.AmpleCurveDegreePositive ===
section
namespace OAI

noncomputable section
namespace PiExponent.CurveDegree
open AlgebraicGeometry CategoryTheory TopologicalSpace
open PiExponentSeshadri.Geometry PiExponentSeshadri.Frames
open PiExponent.SectionZeroIdeal
variable {X : Scheme.{0}}

theorem exists_ample_section_with_zero [IsIntegral X]
    (hdim : topologicalKrullDim X = 1) (L : LineBundle X) (hL : L.IsAmple) :
    ∃ n : ℕ, 0 < n ∧ ∃ s : GlobalSections X (L.pow n).sheaf,
      s ≠ 0 ∧ ∃ y : X, y ∉ sectionOpen X s := by
  classical
  have : Nontrivial X := by
    by_contra h
    have : Subsingleton X := not_nontrivial_iff_subsingleton.mp h
    have hz := topologicalKrullDim_zero_of_discreteTopology X
    rw [hdim] at hz
    norm_num at hz
  obtain ⟨y, hy⟩ := exists_ne (genericPoint X)
  have hclosed := CurveMorphismFinite.isClosed_singleton_of_ne_genericPoint X hdim.le y hy
  let U : X.Opens := ⟨({y} : Set X)ᶜ, hclosed.isOpen_compl⟩
  have hη : genericPoint X ∈ U := by
    change genericPoint X ≠ y
    exact Ne.symm hy
  obtain ⟨n, hn, s, hsη, hsub, -⟩ := hL (genericPoint X) U hη
  refine ⟨n, hn, s, section_ne_zero_of_mem_isoOpen (L.pow n) s (genericPoint X) hsη,
    y, ?_⟩
  intro hys
  exact hsub hys rfl

theorem finite_nonempty_euler_pos [Finite X] [Nonempty X]
    (p : X ⟶ Spec (CommRingCat.of ℂ)) [IsProper p] (d : ℕ) :
    0 < eulerCharacteristic p d (structureSheaf X) := by
  classical
  let : Algebra ℂ Γ(X, ⊤) := (baseScalars p).toAlgebra
  have : FiniteDimensional ℂ Γ(X, ⊤) := proper_finite_functions p
  obtain ⟨x⟩ : Nonempty X := inferInstance
  have : Nontrivial Γ(X, ⊤) := (X.presheaf.germ ⊤ x trivial).hom.domain_nontrivial
  rw [proper_finite_euler]
  change (0 : ℤ) < (Module.finrank ℂ Γ(X, ⊤) : ℤ)
  exact_mod_cast (Module.finrank_pos (R := ℂ) (M := Γ(X, ⊤)))

theorem section_euler_degree_pos [IsIntegral X]
    (p : X ⟶ Spec (CommRingCat.of ℂ)) [IsProper p]
    (hdim : topologicalKrullDim X ≤ 1)
    (L : LineBundle X) (s : GlobalSections X L.sheaf) (hs : s ≠ 0)
    (hzero : ∃ y : X, y ∉ sectionOpen X s)
    (hfiniteO : ∀ n ≤ 1,
      letI := Module.compHom (cohomology (structureSheaf X) n) (baseScalars p)
      FiniteDimensional ℂ (cohomology (structureSheaf X) n))
    (hfiniteL : ∀ n ≤ 1,
      letI := Module.compHom (cohomology L.sheaf n) (baseScalars p)
      FiniteDimensional ℂ (cohomology L.sheaf n))
    [Subsingleton (cohomology (structureSheaf X) 2)] :
    0 < eulerCharacteristic p 1 L.sheaf -
      eulerCharacteristic p 1 (structureSheaf X) := by
  classical
  have hsMono : Mono s := L.mono_section s hs
  let I := zeroIdeal L s
  have hI : I ≠ ⊥ := zeroIdeal_ne_bot L s hs
  let : Finite I.subscheme := finite_subscheme_of_curve p hdim I hI
  let : Fintype I.subscheme := Fintype.ofFinite _
  obtain ⟨y, hy⟩ := hzero
  have hyI : y ∈ I.support := by
    change y ∈ ((zeroIdeal L s).support : Set X)
    rw [zeroIdeal_support]
    exact hy
  have hyrange : y ∈ Set.range I.subschemeι := by
    rw [Scheme.IdealSheafData.range_subschemeι]
    exact hyI
  obtain ⟨z, -⟩ := hyrange
  have : Nonempty I.subscheme := ⟨z⟩
  have heq : ∀ x : X, ∃ U : X.affineOpens, x ∈ U.1 ∧
      ∃ f : (L.pow 0).sheaf.restrict U.1.ι ≅ O U.1.toScheme,
      ∃ e : L.sheaf.restrict U.1.ι ≅ O U.1.toScheme,
        I.ideal U = Ideal.span {U.1.topIso.hom
          (endValue (f.inv ≫ (Scheme.Modules.restrictFunctor U.1.ι).map s ≫ e.hom))} := by
    intro x
    obtain ⟨U, hx, ⟨e⟩, -⟩ := common_affine_frames L L x
    refine ⟨U, hx, Scheme.Modules.restrictUnitIso U.1.ι, e, ?_⟩
    simpa only [coefficient, restrictSection, Category.assoc] using! zeroIdeal_on_frame L s U e
  have : Subsingleton (cohomology (L.pow 0).sheaf 2) := by
    change Subsingleton (cohomology (structureSheaf X) 2)
    infer_instance
  have hdegree := @CartierDegreeLength.cartier_euler_difference_eq_sum_local_lengths
    X inferInstance p inferInstance hdim (L.pow 0) L s hsMono I hI heq hfiniteO hfiniteL inferInstance
  change eulerCharacteristic p 1 L.sheaf -
    eulerCharacteristic p 1 (structureSheaf X) = _ at hdegree
  have hsum := proper_finite_euler_eq_sum_stalk_lengths (I.subschemeι ≫ p) 1
  have hpos := finite_nonempty_euler_pos (I.subschemeι ≫ p) 1
  rw [hdegree]
  rwa [hsum] at hpos

theorem ample_euler_degree_pos [IsIntegral X]
    (p : X ⟶ Spec (CommRingCat.of ℂ)) [IsProper p]
    (hdim : topologicalKrullDim X = 1)
    (L : LineBundle X) (hL : L.IsAmple)
    (hfinite : FiniteLineCohomology p) :
    0 < eulerCharacteristic p 1 L.sheaf -
      eulerCharacteristic p 1 (structureSheaf X) := by
  have hH2 : LineCohomologyTwoZero X := by
    intro M
    exact ⟨fun a b =>
      (NumericalAmpleness.lineBundle_cohomology_zero_of_dimension_le 1 p L hL M
        hdim.le 2 (by omega) a).trans
      (NumericalAmpleness.lineBundle_cohomology_zero_of_dimension_le 1 p L hL M
        hdim.le 2 (by omega) b).symm⟩
  obtain ⟨n, hn, s, hs, hzero⟩ := exists_ample_section_with_zero hdim L hL
  have : Subsingleton (cohomology (structureSheaf X) 2) := hH2 (L.pow 0)
  have hpos := section_euler_degree_pos p hdim.le (L.pow n) s hs hzero
    (hfinite (L.pow 0)) (hfinite (L.pow n))
  rw [power_euler p hdim.le L hL hfinite hH2 L n] at hpos
  have hnz : (0 : ℤ) < n := by exact_mod_cast hn
  exact (mul_pos_iff_of_pos_left hnz).mp hpos

theorem finite_line_cohomology_of_ample [IsIntegral X]
    (p : X ⟶ Spec (CommRingCat.of ℂ)) [IsProper p]
    (H : LineBundle X) (hH : H.IsAmple) : FiniteLineCohomology p := by
  intro M q _
  let := GeometrySupport.LineBundleCoherent.lineBundle_isFinitePresentation M
  exact AmpleCohomologyFinite.cohomology_finite_of_ample p H hH M.sheaf q

theorem euler_degree_pos_of_ample [IsIntegral X]
    (p : X ⟶ Spec (CommRingCat.of ℂ)) [IsProper p]
    (hdim : topologicalKrullDim X = 1) (L : LineBundle X) (hL : L.IsAmple) :
    0 < eulerCharacteristic p 1 L.sheaf -
      eulerCharacteristic p 1 (structureSheaf X) :=
  ample_euler_degree_pos p hdim L hL (finite_line_cohomology_of_ample p L hL)

end PiExponent.CurveDegree

namespace PiExponent.NumericalAmpleness
open AlgebraicGeometry CategoryTheory
open PiExponentSeshadri.Geometry

theorem curveDegree_pos_of_ample
    {X : Scheme.{0}} (p : X ⟶ Spec (CommRingCat.of ℂ)) [IsProper p]
    (L : LineBundle X) (hL : L.IsAmple) (C : IntegralCurve X) :
    0 < curveDegree p L C := by
  exact CurveDegree.euler_degree_pos_of_ample (C.embedding ≫ p) C.dimension
    (L.pullback C.embedding) (LineBundle.IsAmple.pullback_closedImmersion L hL C.embedding)

end PiExponent.NumericalAmpleness

end

end OAI
end

-- === MOD: OAI.NumberTheory.PiExponent.Geometry.SectionZeroStalk ===
section
namespace OAI

noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace
open PiExponentSeshadri.Geometry PiExponentSeshadri.Frames

namespace PiExponent.SectionZeroStalk

theorem stalkMap_ker_eq_map_affine_ker
    {X Y : Scheme} (f : Y ⟶ X) [IsClosedImmersion f]
    (U : X.Opens) (hU : IsAffineOpen U) (y : Y) (hy : f y ∈ U) :
    RingHom.ker (f.stalkMap y).hom =
      (RingHom.ker (f.app U).hom).map (X.presheaf.germ U (f y) hy).hom := by
  let V := f ⁻¹ᵁ U
  have hV : IsAffineOpen V := hU.preimage f
  let q := hU.primeIdealOf ⟨f y, hy⟩
  let p := hV.primeIdealOf ⟨y, hy⟩
  let φ := (f.app U).hom
  let := X.presheaf.algebra_section_stalk ⟨f y, hy⟩
  let := Y.presheaf.algebra_section_stalk (⟨y, hy⟩ : V)
  let := hU.isLocalization_stalk ⟨f y, hy⟩
  let := hV.isLocalization_stalk ⟨y, hy⟩
  have hqp : p.asIdeal.comap φ = q.asIdeal := by
    have h := IsAffineOpen.comap_primeIdealOf_appLE U hU V hV le_rfl hy (f := f)
    simpa only [V, Scheme.Hom.appLE_eq_app, PrimeSpectrum.comap_asIdeal, φ, p, q] using congrArg PrimeSpectrum.asIdeal h
  have hmon : q.asIdeal.primeCompl.map φ = p.asIdeal.primeCompl := by
    simpa only [hqp] using p.asIdeal.map_primeCompl_comap_of_surjective φ (f.app_surjective U hU)
  have hf : (f.stalkMap y).hom =
      (IsLocalization.map (Y.presheaf.stalk y) φ
        (hmon.symm ▸ q.asIdeal.primeCompl.le_comap_map) : X.presheaf.stalk (f y) →+* Y.presheaf.stalk y) := by
    apply IsLocalization.ringHom_ext q.asIdeal.primeCompl
    ext a
    rw [RingHom.comp_apply, RingHom.comp_apply, IsLocalization.map_eq]
    exact Scheme.Hom.germ_stalkMap_apply f U y hy a
  rw [hf, IsLocalization.ker_map (Y.presheaf.stalk y) φ hmon]
  rfl

variable {X : Scheme.{0}}

theorem zero_stalk_kernel (L : LineBundle X) (s : GlobalSections X L.sheaf)
    (U : X.affineOpens) (e : L.sheaf.restrict U.1.ι ≅ O U.1.toScheme)
    (y : (SectionZeroIdeal.zeroIdeal L s).subscheme)
    (hy : (SectionZeroIdeal.zeroIdeal L s).subschemeι y ∈ U.1) :
    RingHom.ker ((SectionZeroIdeal.zeroIdeal L s).subschemeι.stalkMap y).hom =
      Ideal.span {(X.presheaf.germ U.1 _ hy)
        (U.1.topIso.hom (coefficient e (restrictSection U.1.ι s)))} := by
  rw [stalkMap_ker_eq_map_affine_ker _ U.1 U.2 y hy,
    (SectionZeroIdeal.zeroIdeal L s).ker_subschemeι_app U,
    SectionZeroIdeal.zeroIdeal_on_frame L s U e,
    Ideal.map_span, Set.image_singleton]

public def sectionGerm (L : LineBundle X) (s : GlobalSections X L.sheaf)
    (U : X.affineOpens) (e : L.sheaf.restrict U.1.ι ≅ O U.1.toScheme)
    (x : X) (hx : x ∈ U.1) : X.presheaf.stalk x :=
  (X.presheaf.germ U.1 x hx) (U.1.topIso.hom (coefficient e (restrictSection U.1.ι s)))

public def zeroStalkQuotientEquiv (L : LineBundle X) (s : GlobalSections X L.sheaf)
    (U : X.affineOpens) (e : L.sheaf.restrict U.1.ι ≅ O U.1.toScheme)
    (y : (SectionZeroIdeal.zeroIdeal L s).subscheme)
    (hy : (SectionZeroIdeal.zeroIdeal L s).subschemeι y ∈ U.1) :
    (X.presheaf.stalk ((SectionZeroIdeal.zeroIdeal L s).subschemeι y) ⧸
      Ideal.span {sectionGerm L s U e _ hy}) ≃+*
      (SectionZeroIdeal.zeroIdeal L s).subscheme.presheaf.stalk y :=
  (Ideal.quotEquivOfEq (zero_stalk_kernel L s U e y hy).symm).trans
    (RingHom.quotientKerEquivOfSurjective
      ((SectionZeroIdeal.zeroIdeal L s).subschemeι.stalkMap_surjective y))

theorem intrinsic_length_eq_of_ringEquiv {A B : Type*} [CommRing A] [CommRing B]
    (e : A ≃+* B) : Module.length A A = Module.length B B := by
  apply WithBot.coe_injective
  rw [Module.coe_length, Module.coe_length]
  exact Order.krullDim_eq_of_orderIso e.idealComapOrderIso.symm

theorem sectionGerm_ne_zero [IsIntegral X]
    (L : LineBundle X) (s : GlobalSections X L.sheaf) (hs : s ≠ 0)
    (U : X.affineOpens) (e : L.sheaf.restrict U.1.ι ≅ O U.1.toScheme)
    (x : X) (hx : x ∈ U.1) : sectionGerm L s U e x hx ≠ 0 := by
  let : Nonempty U.1.toScheme := ⟨⟨x,hx⟩⟩
  intro h
  have hg : U.1.topIso.hom (coefficient e (restrictSection U.1.ι s)) = 0 :=
    (map_eq_zero_iff _ (germ_injective_of_isIntegral X x hx)).mp h
  have hc : coefficient e (restrictSection U.1.ι s) = 0 :=
    (map_eq_zero_iff _ (ConcreteCategory.bijective_of_isIso U.1.topIso.hom).injective).mp hg
  apply hs
  apply L.restricted_coefficient_injective U.1.ι e
  exact hc.trans ((congrArg (coefficient e)
    (restrictSection_zero (M := L.sheaf) U.1.ι)).trans (coefficient_zero e)).symm

theorem zero_stalk_length_eq_order [IsIntegral X]
    (L : LineBundle X) (s : GlobalSections X L.sheaf) (hs : s ≠ 0)
    (U : X.affineOpens) (e : L.sheaf.restrict U.1.ι ≅ O U.1.toScheme)
    (y : (SectionZeroIdeal.zeroIdeal L s).subscheme)
    (hy : (SectionZeroIdeal.zeroIdeal L s).subschemeι y ∈ U.1)
    [IsDiscreteValuationRing (X.presheaf.stalk ((SectionZeroIdeal.zeroIdeal L s).subschemeι y))] :
    Module.length ((SectionZeroIdeal.zeroIdeal L s).subscheme.presheaf.stalk y)
      ((SectionZeroIdeal.zeroIdeal L s).subscheme.presheaf.stalk y) =
      IsDiscreteValuationRing.addVal
        (X.presheaf.stalk ((SectionZeroIdeal.zeroIdeal L s).subschemeι y))
        (sectionGerm L s U e _ hy) := by
  let A := X.presheaf.stalk ((SectionZeroIdeal.zeroIdeal L s).subschemeι y)
  let c : A := sectionGerm L s U e _ hy
  have hlen := intrinsic_length_eq_of_ringEquiv (zeroStalkQuotientEquiv L s U e y hy)
  have hsc : Module.length A (A ⧸ Ideal.span {c}) =
      Module.length (A ⧸ Ideal.span {c}) (A ⧸ Ideal.span {c}) :=
    Module.length_eq_of_surjective (M := A ⧸ Ideal.span {c}) Ideal.Quotient.mk_surjective
  exact hlen.symm.trans (hsc.symm.trans
    (CurveLocalOrder.length_quotient_span_eq_addVal (sectionGerm_ne_zero L s hs U e _ hy)))

end PiExponent.SectionZeroStalk

end

end OAI
end

-- === MOD: OAI.NumberTheory.PiExponent.LocalAlgebra.IntegralAffineOpenDimension ===
section
namespace OAI

noncomputable section
namespace PiExponent.IntegralAffineOpenDimension
open CategoryTheory AlgebraicGeometry TopologicalSpace
universe u
variable {k : Type u} [Field k] {X : Scheme.{u}} [IsIntegral X]
variable (p : X ⟶ Spec (.of k))

public def chartConstants (U : X.affineOpens) : k →+* Γ(X, U.1) :=
  (Spec.preimage (U.2.fromSpec ≫ p)).hom

public abbrev chartAlgebra (U : X.affineOpens) : Algebra k Γ(X, U.1) :=
  (chartConstants p U).toAlgebra

public abbrev functionFieldAlgebra : Algebra k X.functionField :=
  (Spec.preimage (X.fromSpecStalk (genericPoint X) ≫ p)).hom.toAlgebra

theorem germToFunctionField_fromSpec (U : X.affineOpens) [Nonempty U.1] :
    Spec.map (X.germToFunctionField U.1) ≫ U.2.fromSpec =
      X.fromSpecStalk (genericPoint X) :=
  U.2.fromSpecStalk_eq_fromSpecStalk _

theorem chart_functionField_scalarTower (U : X.affineOpens) [Nonempty U.1] :
    letI := chartAlgebra p U
    letI := functionFieldAlgebra p
    IsScalarTower k Γ(X, U.1) X.functionField := by
  let := chartAlgebra p U
  let := functionFieldAlgebra p
  have h : Spec.preimage (U.2.fromSpec ≫ p) ≫ X.germToFunctionField U.1 =
      Spec.preimage (X.fromSpecStalk (genericPoint X) ≫ p) := by
    apply Spec.map_injective
    rw [Spec.map_comp, Spec.map_preimage, ← Category.assoc,
      germToFunctionField_fromSpec, Spec.map_preimage]
  exact IsScalarTower.of_algebraMap_eq' (CommRingCat.hom_ext_iff.mp h).symm

omit [IsIntegral X] in
theorem chart_finiteType [LocallyOfFiniteType p] (U : X.affineOpens) :
    letI := chartAlgebra p U
    Algebra.FiniteType k Γ(X, U.1) := by
  let := chartAlgebra p U
  have h : LocallyOfFiniteType (Spec.map (Spec.preimage (U.2.fromSpec ≫ p))) := by
    rw [Spec.map_preimage]
    let hOpen : IsOpenImmersion U.2.fromSpec := U.2.isOpenImmersion_fromSpec
    let : LocallyOfFiniteType U.2.fromSpec :=
      @locallyOfFiniteType_of_isOpenImmersion _ _ U.2.fromSpec hOpen
    exact locallyOfFiniteType_comp U.2.fromSpec p
  have h' : RingHom.FiniteType (chartConstants p U) := HasRingHomProperty.Spec_iff.mp h
  exact RingHom.finiteType_algebraMap.mp h'

theorem chart_ring_dimension [LocallyOfFiniteType p] (U : X.affineOpens) [Nonempty U.1] :
    letI := functionFieldAlgebra p
    ringKrullDim Γ(X, U.1) = ((Algebra.trdeg k X.functionField).toNat : WithBot ℕ∞) := by
  let := chartAlgebra p U
  let := functionFieldAlgebra p
  let := chart_functionField_scalarTower p U
  let := chart_finiteType p U
  let := functionField_isFractionRing_of_isAffineOpen X U.1 U.2
  let : FaithfulSMul Γ(X, U.1) X.functionField :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr (IsFractionRing.injective _ _)
  rw [PiExponentJets.W24.finiteType_domain_krullDim_eq_trdeg k Γ(X, U.1),
    PiExponentJets.W24.localization_trdeg_toNat_eq k Γ(X, U.1) X.functionField
      (nonZeroDivisors Γ(X, U.1))]

omit [IsIntegral X] in
theorem affine_dimension_eq_ring (U : X.affineOpens) :
    topologicalKrullDim U.1 = ringKrullDim Γ(X, U.1) := by
  have h := U.2.isoSpec.hom.homeomorph.isHomeomorph.topologicalKrullDim_eq
  change topologicalKrullDim U.1 = topologicalKrullDim (PrimeSpectrum Γ(X, U.1)) at h
  exact h.trans (PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim _)

theorem affine_open_dimension_eq [LocallyOfFiniteType p] (U : X.affineOpens) [Nonempty U.1] :
    topologicalKrullDim U.1 = topologicalKrullDim X := by
  let := functionFieldAlgebra p
  have hU : topologicalKrullDim U.1 =
      ((Algebra.trdeg k X.functionField).toNat : WithBot ℕ∞) :=
    (affine_dimension_eq_ring U).trans (chart_ring_dimension p U)
  apply le_antisymm (topologicalKrullDim_subspace_le X U.1)
  change topologicalKrullDim X ≤ topologicalKrullDim U.1
  rw [hU]
  apply PiExponent.NumericalAmpleness.dimension_le_of_local_bound
  intro x
  obtain ⟨V, hV, hxV, _⟩ := exists_isAffineOpen_mem_and_subset (Opens.mem_top x)
  let : Nonempty V := ⟨⟨x, hxV⟩⟩
  exact ⟨V, hxV, ((affine_dimension_eq_ring ⟨V, hV⟩).trans
    (chart_ring_dimension p ⟨V, hV⟩)).le⟩

theorem affine_ring_dimension_eq [LocallyOfFiniteType p] (U : X.affineOpens) [Nonempty U.1] :
    ringKrullDim Γ(X, U.1) = topologicalKrullDim X :=
  (affine_dimension_eq_ring U).symm.trans (affine_open_dimension_eq p U)

end PiExponent.IntegralAffineOpenDimension

end

end OAI
end

-- === MOD: OAI.NumberTheory.PiExponent.Polynomials.NestedPolynomialSwap ===
section
namespace OAI

noncomputable section

namespace PiExponent.FormalMatrixBridge

public def nestedPolynomialSwap (R : Type*) [CommRing R] (m : ℕ) :
    MvPolynomial (Fin m) (Polynomial R) ≃ₐ[R] Polynomial (MvPolynomial (Fin m) R) :=
  (MvPolynomial.mapAlgEquiv (Fin m) (MvPolynomial.uniqueAlgEquiv R Unit).symm).trans
    ((MvPolynomial.commAlgEquiv R (Fin m) Unit).trans
      ((MvPolynomial.uniqueAlgEquiv (MvPolynomial (Fin m) R) Unit).restrictScalars R))

theorem coeff_commAlgEquiv {R σ τ : Type*} [CommRing R]
    (p : MvPolynomial σ (MvPolynomial τ R)) (b : σ →₀ ℕ) (c : τ →₀ ℕ) :
    ((MvPolynomial.commAlgEquiv R σ τ p).coeff c).coeff b = (p.coeff b).coeff c := by
  classical
  induction p using MvPolynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add, MvPolynomial.coeff_add, hp, hq]
  | monomial d a =>
    induction a using MvPolynomial.induction_on' with
    | add a e ha he =>
      simpa only [map_add, MvPolynomial.coeff_add]
        using congrArg₂ (· + ·) ha he
    | monomial e r =>
      have hs : MvPolynomial.commAlgEquiv R σ τ
          (MvPolynomial.monomial d (MvPolynomial.monomial e r)) =
          MvPolynomial.monomial e (MvPolynomial.monomial d r) :=
        AddMonoidAlgebra.commAlgEquiv_single_single (R := R) d e r
      rw [hs]
      simp only [MvPolynomial.coeff_monomial]
      split_ifs <;> simp_all

theorem coeff_nestedPolynomialSwap {R : Type*} [CommRing R] {m : ℕ}
    (p : MvPolynomial (Fin m) (Polynomial R)) (s : ℕ) (b : Fin m →₀ ℕ) :
    ((nestedPolynomialSwap R m p).coeff s).coeff b = (p.coeff b).coeff s := by
  change ((MvPolynomial.uniqueAlgEquiv (MvPolynomial (Fin m) R) Unit
    (MvPolynomial.commAlgEquiv R (Fin m) Unit
      (MvPolynomial.mapAlgEquiv (Fin m) (MvPolynomial.uniqueAlgEquiv R Unit).symm p))).coeff s).coeff b = _
  rw [MvPolynomial.coeff_uniqueAlgEquiv, coeff_commAlgEquiv]
  rw [MvPolynomial.mapAlgEquiv_apply, MvPolynomial.coeff_map]
  change (((MvPolynomial.uniqueAlgEquiv R Unit).symm (p.coeff b)).coeff
    (Finsupp.single () s)) = _
  rw [MvPolynomial.coeff_uniqueAlgEquiv_symm]
  simp

end PiExponent.FormalMatrixBridge

end

end OAI
end

-- === MOD: OAI.NumberTheory.PiExponent.Approximation.FormalMatrixBridge ===
section
namespace OAI

noncomputable section

namespace PiExponent.FormalMatrixBridge

open MvPowerSeries
open scoped BigOperators

public def flatten (m : ℕ) :
    MvPolynomial (Fin m) (Polynomial ℂ) →ₐ[ℂ] MvPowerSeries (Fin (m+1)) ℂ :=
  (MvPolynomial.coeToMvPowerSeries.algHom ℂ).comp
    ((MvPolynomial.finSuccEquiv ℂ m).symm.toAlgHom.comp
      (nestedPolynomialSwap ℂ m).toAlgHom)

@[simp] theorem coeff_flatten {m : ℕ}
    (p : MvPolynomial (Fin m) (Polynomial ℂ)) (d : Fin (m+1) →₀ ℕ) :
    coeff d (flatten m p) = (p.coeff d.tail).coeff (d 0) := by
  change ((MvPolynomial.finSuccEquiv ℂ m).symm (nestedPolynomialSwap ℂ m p)).coeff d = _
  rw [← Finsupp.cons_tail d, ← MvPolynomial.finSuccEquiv_coeff_coeff,
    AlgEquiv.apply_symm_apply]
  exact coeff_nestedPolynomialSwap p (d 0) d.tail

@[simp] theorem flatten_C {m : ℕ} (p : Polynomial ℂ) :
    flatten m (MvPolynomial.C p) = FormalLogJet.liftSeries m (p : PowerSeries ℂ) := by
  classical
  ext d
  rw [coeff_flatten, FormalLogJet.coeff_liftSeries]
  simp only [MvPolynomial.coeff_C, Polynomial.coeff_coe]
  split_ifs <;> simp_all

@[simp] theorem flatten_X {m : ℕ} (i : Fin m) :
    flatten m (MvPolynomial.X i) = X i.succ := by
  classical
  ext d
  rw [coeff_flatten, MvPolynomial.coeff_X, coeff_X]
  have hd : d = Finsupp.single i.succ 1 ↔
      d.tail = Finsupp.single i 1 ∧ d 0 = 0 := by
    conv_lhs => rw [← Finsupp.cons_tail d]
    exact Finsupp.cons_eq_single_succ_iff i
  simp only [hd]
  by_cases ht : Finsupp.single i 1 = d.tail
  · rw [if_pos ht]
    have ht' : d.tail = Finsupp.single i 1 := ht.symm
    simp only [ht', true_and, Polynomial.coeff_one]
  · rw [if_neg ht, Polynomial.coeff_zero]
    have ht' : ¬ d.tail = Finsupp.single i 1 := Ne.symm ht
    simp only [ht', false_and, ite_false]

theorem flatten_literalJetSubstitution {m : ℕ}
    (r : Fin m → ℂ) (T : Fin m → ℕ) (j : ℕ)
    (p : PiExponentApprox.FramePolynomial m) :
    flatten m (literalJetSubstitution r
      (fun i => InterpolationMatrix.truncatedLog (T i)) j p) =
      FormalLogTruncation.truncatedFormalJet (fun i => (j : ℂ) * r i) T p := by
  have hh : (flatten m).comp
      (literalJetSubstitution r (fun i => InterpolationMatrix.truncatedLog (T i)) j) =
        FormalLogTruncation.truncatedFormalJet (fun i => (j : ℂ) * r i) T := by
    ext i
    cases i using Fin.cases with
    | zero =>
      simp [literalJetSubstitution, FormalLogTruncation.truncatedFormalJet]
    | succ i =>
      simp [literalJetSubstitution, FormalLogTruncation.truncatedFormalJet,
        InterpolationMatrix.truncatedLog, add_assoc, add_left_comm, add_comm]
  exact DFunLike.congr_fun hh p

theorem coeff_truncatedFormalJet {m : ℕ}
    (r : Fin m → ℂ) (T : Fin m → ℕ) (j : ℕ)
    (p : PiExponentApprox.FramePolynomial m) (d : Fin (m+1) →₀ ℕ) :
    coeff d (FormalLogTruncation.truncatedFormalJet
      (fun i => (j : ℂ) * r i) T p) =
      ((literalJetSubstitution r (fun i => InterpolationMatrix.truncatedLog (T i)) j p).coeff
        d.tail).coeff (d 0) := by
  rw [← flatten_literalJetSubstitution, coeff_flatten]

@[simp] theorem exponentVector_tail {m : ℕ} (a : Fin (m+1) → ℕ) :
    (InterpolationMatrix.exponentVector a).tail =
      InterpolationMatrix.exponentVector (fun i => a i.succ) := by
  ext i
  simp [Finsupp.tail_apply]

theorem entry_eq_coeff_truncatedFormalJet {m : ℕ}
    (r : Fin m → ℂ) (T : Fin m → ℕ) (j : ℕ)
    (b e : Fin (m+1) → ℕ) :
    InterpolationMatrix.entry r (fun i => InterpolationMatrix.truncatedLog (T i))
      j (b 0) (fun i => b i.succ) (e 0) (fun i => e i.succ) =
      coeff (InterpolationMatrix.exponentVector b)
        (FormalLogTruncation.truncatedFormalJet (fun i => (j : ℂ) * r i) T
          (MvPolynomial.monomial (InterpolationMatrix.exponentVector e) 1)) := by
  rw [coeff_truncatedFormalJet, literalJetSubstitution_monomial]
  simp [InterpolationMatrix.entry]

theorem truncatedLogMatrix_mulVec_eq_coeff {m : ℕ}
    (K : ℕ) (w0 v0 θ : ℝ) (w : Fin m → ℝ) (H : ℝ)
    (r : Fin m → ℂ) (T : Fin m → ℕ)
    (x : InterpolationMatrix.Column w0 w H → ℂ)
    (ρ : InterpolationMatrix.Row K v0 θ w H) :
    (InterpolationMatrix.truncatedLogMatrix K w0 v0 θ w H r T).mulVecLin x ρ =
      coeff (InterpolationMatrix.exponentVector ρ.2.val)
        (FormalLogTruncation.truncatedFormalJet (fun i => (ρ.1.val : ℂ) * r i) T
          (polynomialOfCoefficients
            (realWeightedSimplex (InterpolationMatrix.columnWeights w0 w) H) x)) := by
  rw [coeff_truncatedFormalJet, literalJetSubstitution_polynomialOfCoefficients]
  simpa only [exponentVector_tail, InterpolationMatrix.exponentVector_apply,
    InterpolationMatrix.linearEvaluation, InterpolationMatrix.truncatedLogMatrix] using
    InterpolationMatrix.linearEvaluation_eq_coeff K w0 v0 θ w H r
      (fun i => InterpolationMatrix.truncatedLog (T i)) x ρ

end PiExponent.FormalMatrixBridge

end

end OAI
end

-- === MOD: OAI.NumberTheory.PiExponent.Approximation.FormalMatrixSurjectivity ===
section
namespace OAI

noncomputable section

namespace PiExponent.FormalMatrixBridge

open MvPowerSeries

theorem truncatedLogMatrix_surjective_of_rational_packets {m : ℕ} {α : Type*}
    (K : ℕ) (w0 v0 θ : ℝ) (w : Fin m → ℝ) (H : ℚ)
    (hw0 : 0 < w0) (hw : ∀ i, 0 < w i)
    (V : Fin (m+1) → ℚ) (hV : ∀ i, 0 < V i)
    (hrow : ∀ i, (V i : ℝ) = InterpolationMatrix.rowWeights v0 θ w i)
    (r : Fin m → ℂ) (T : Fin m → ℕ)
    (P : α → PiExponentApprox.FramePolynomial m)
    (hdegree : ∀ a, PiExponentApprox.HasWeightedDegreeLE
      (InterpolationMatrix.columnWeights w0 w) (H : ℝ) (P a))
    (hpacket : Function.Surjective (fun a => fun j : Fin K =>
      JetGeometry.rationalCoefficientPacket V H
        (FormalLogTruncation.truncatedFormalJet (fun i => (j.val : ℂ) * r i) T (P a)))) :
    Function.Surjective
      (InterpolationMatrix.truncatedLogMatrix K w0 v0 θ w (H : ℝ) r T).mulVecLin := by
  classical
  have hrow' : (fun i => (V i : ℝ)) = InterpolationMatrix.rowWeights v0 θ w := funext hrow
  have hW : ∀ i, 0 < InterpolationMatrix.columnWeights w0 w i := by
    intro i
    exact Fin.cases hw0 hw i
  intro y
  let e := rationalJetIndexEquiv V hV H
  let z : Fin K → JetGeometry.RationalCoefficientPacket (R := ℂ) V H :=
    fun j d => y (j, ⟨(e d).val, by
      simpa only [← hrow'] using (e d).property⟩)
  obtain ⟨a, ha⟩ := hpacket z
  let x : InterpolationMatrix.Column w0 w (H : ℝ) → ℂ :=
    fun c => (P a).coeff (InterpolationMatrix.exponentVector c.val)
  refine ⟨x, ?_⟩
  funext ρ
  rw [truncatedLogMatrix_mulVec_eq_coeff]
  change coeff (InterpolationMatrix.exponentVector ρ.2.val)
    (FormalLogTruncation.truncatedFormalJet (fun i => (ρ.1.val : ℂ) * r i) T
      (polynomialOfCoefficients
        (realWeightedSimplex (InterpolationMatrix.columnWeights w0 w) (H : ℝ))
        (fun c => (P a).coeff (InterpolationMatrix.exponentVector c.val)))) = y ρ
  rw [polynomialOfCoefficients_of_weighted _ hW _ (P a) (hdegree a)]
  let b : ↥(strictWeightedSimplex (fun i => (V i : ℝ)) (H : ℝ)) :=
    ⟨ρ.2.val, by simpa only [hrow'] using ρ.2.property⟩
  have hh := congrFun (congrFun ha ρ.1) (e.symm b)
  change coeff (e.symm b).val
    (FormalLogTruncation.truncatedFormalJet (fun i => (ρ.1.val : ℂ) * r i) T (P a)) =
      z ρ.1 (e.symm b) at hh
  simpa only [e, rationalJetIndexEquiv_symm_val, b, z, Equiv.apply_symm_apply] using hh

theorem truncatedLogMatrix_surjective_of_formalLog_packets {m : ℕ} {α : Type*}
    (K : ℕ) (w0 v0 θ : ℝ) (w : Fin m → ℝ) (H : ℚ)
    (hw0 : 0 < w0) (hw : ∀ i, 0 < w i)
    (V : Fin (m+1) → ℚ) (hV : ∀ i, 0 < V i)
    (hrow : ∀ i, (V i : ℝ) = InterpolationMatrix.rowWeights v0 θ w i)
    (r : Fin m → ℂ) (T : Fin m → ℕ)
    (hT : ∀ i, V i.succ ≤ (T i : ℚ) * V 0)
    (P : α → PiExponentApprox.FramePolynomial m)
    (hdegree : ∀ a, PiExponentApprox.HasWeightedDegreeLE
      (InterpolationMatrix.columnWeights w0 w) (H : ℝ) (P a))
    (hpacket : Function.Surjective (fun a => fun j : Fin K =>
      JetGeometry.rationalCoefficientPacket V H
        (FormalLogJet.formalJet (fun i => (j.val : ℂ) * r i) (P a)))) :
    Function.Surjective
      (InterpolationMatrix.truncatedLogMatrix K w0 v0 θ w (H : ℝ) r T).mulVecLin := by
  apply truncatedLogMatrix_surjective_of_rational_packets
    K w0 v0 θ w H hw0 hw V hV hrow r T P hdegree
  exact (FormalLogTruncation.formalLog_packets_surjective_iff_truncated
    V (fun i => (hV i).le) H T hT (fun j : Fin K => fun i => (j.val : ℂ) * r i) P).mp hpacket

end PiExponent.FormalMatrixBridge

end

end OAI
end

-- === MOD: OAI.NumberTheory.PiExponent.Approximation.AdmissibleMatrixInterpolation ===
section
namespace OAI

noncomputable section
namespace PiExponent.AdmissibleMatrixInterpolation
open Filter
open DeterminantContradiction AdmissibleBlowupGeometry
variable {ν : ℝ} (d : FixedData ν)

theorem degreeWeights_eq_matrix (i : Fin (d.m+1)) :
    (d.curveDegreeWeights i : ℝ) =
      InterpolationMatrix.columnWeights d.w0
        (MatrixArithmetic.logWeights (finiteDenominators d)) i := by
  refine Fin.cases ?_ (fun j => ?_) i
  · rfl
  · simp only [AdmissibleParameters.curveDegreeWeights_succ,
      d.cast_rationalWeight, InterpolationMatrix.columnWeights, Fin.cases_succ,
      logWeights_eq]

theorem jetWeights_eq_matrix (i : Fin (d.m+1)) :
    (d.curveJetWeights i : ℝ) =
      InterpolationMatrix.rowWeights d.v0 d.base.theta
        (MatrixArithmetic.logWeights (finiteDenominators d)) i := by
  refine Fin.cases ?_ (fun j => ?_) i
  · rfl
  · simp only [AdmissibleParameters.curveJetWeights_succ, Rat.cast_div,
      d.cast_rationalWeight, InterpolationMatrix.rowWeights, Fin.cases_succ,
      logWeights_eq]

theorem actual_truncation_weight_bound (i : Fin d.m) :
    d.curveJetWeights i.succ ≤
      (MatrixArithmetic.truncationOrders (finiteDenominators d) d.F0 d.v0 i : ℚ) *
        d.curveJetWeights 0 := by
  have hw : 0 < MatrixArithmetic.logWeights (finiteDenominators d) i := by
    rw [logWeights_eq]
    exact zero_lt_one.trans_le (d.x_one_le _)
  have hF : 1 / (d.base.theta : ℝ) < d.F0 :=
    (div_lt_div_of_pos_right (by norm_num : (1 : ℝ) < 2) d.base.theta_pos).trans d.F0_large
  have hceil := Nat.le_ceil
    (d.F0 * MatrixArithmetic.logWeights (finiteDenominators d) i / (d.v0 : ℝ))
  have hbound : MatrixArithmetic.logWeights (finiteDenominators d) i / (d.base.theta : ℝ) ≤
      (MatrixArithmetic.truncationOrders (finiteDenominators d) d.F0 d.v0 i : ℝ) *
        (d.v0 : ℝ) := by
    calc
      _ = (1 / (d.base.theta : ℝ)) *
          MatrixArithmetic.logWeights (finiteDenominators d) i := by ring
      _ ≤ d.F0 * MatrixArithmetic.logWeights (finiteDenominators d) i :=
        mul_le_mul_of_nonneg_right hF.le hw.le
      _ ≤ _ := (div_le_iff₀ d.v0_pos).mp hceil
  have hcast : (d.curveJetWeights i.succ : ℝ) ≤
      (MatrixArithmetic.truncationOrders (finiteDenominators d) d.F0 d.v0 i : ℝ) *
        (d.curveJetWeights 0 : ℝ) := by
    simpa only [AdmissibleParameters.curveJetWeights_zero,
      AdmissibleParameters.curveJetWeights_succ, Rat.cast_div,
      d.cast_rationalWeight, logWeights_eq] using hbound
  exact_mod_cast hcast

theorem matrix_degree_of_supportBound (H : ℝ) (P : PiExponentApprox.FramePolynomial d.m)
    (hP : WeightedSliceDegree.SupportBound (fun i => (d.curveDegreeWeights i : ℝ)) H P) :
    PiExponentApprox.HasWeightedDegreeLE
      (InterpolationMatrix.columnWeights d.w0
        (MatrixArithmetic.logWeights (finiteDenominators d))) H P := by
  intro a ha
  have h := hP a ha
  have hw : (fun i => (d.curveDegreeWeights i : ℝ)) =
      InterpolationMatrix.columnWeights d.w0
        (MatrixArithmetic.logWeights (finiteDenominators d)) :=
    funext (degreeWeights_eq_matrix d)
  rw [hw] at h
  simpa only [PiExponentApprox.monomialWeight, Finsupp.weight_eq_sum, nsmul_eq_mul] using h

theorem actualMatrix_surjective_of_formalPackets {α : Type*} (H : ℚ)
    (P : α → PiExponentApprox.FramePolynomial d.m)
    (hdegree : ∀ a, WeightedSliceDegree.SupportBound
      (fun i => (d.curveDegreeWeights i : ℝ)) (H : ℝ) (P a))
    (hpacket : Function.Surjective (fun a => fun j : Fin d.K =>
      JetGeometry.rationalCoefficientPacket d.curveJetWeights H
        (FormalLogJet.formalJet (d.curveCenters j) (P a)))) :
    Function.Surjective (actualMatrix d (H : ℝ)).mulVecLin := by
  apply FormalMatrixBridge.truncatedLogMatrix_surjective_of_formalLog_packets
    d.K d.w0 d.v0 d.base.theta
    (MatrixArithmetic.logWeights (finiteDenominators d)) H
    d.w0_pos (fun i => ?_) d.curveJetWeights d.curveJetWeights_pos
    (jetWeights_eq_matrix d)
    (MatrixArithmetic.rationalCenters (finiteNumerators d) (finiteDenominators d))
    (MatrixArithmetic.truncationOrders (finiteDenominators d) d.F0 d.v0)
    (actual_truncation_weight_bound d) P
    (fun a => matrix_degree_of_supportBound d _ _ (hdegree a)) hpacket
  rw [logWeights_eq]
  exact zero_lt_one.trans_le (d.x_one_le _)

public def WeightedPolynomials (n : ℕ) :=
  {P : PiExponentApprox.FramePolynomial d.m //
    WeightedSliceDegree.SupportBound (fun i => (d.curveDegreeWeights i : ℝ))
      ((n : ℝ) * (scale d).radius) P}

public def packetMap (n : ℕ) (P : WeightedPolynomials d n) :=
  fun j : Fin d.K => JetGeometry.rationalCoefficientPacket d.curveJetWeights
    ((n : ℚ) * (scale d).radius) (FormalLogJet.formalJet (d.curveCenters j) P.val)

theorem packetMap_surjective_of_family {α : Type*} (n : ℕ)
    (P : α → PiExponentApprox.FramePolynomial d.m)
    (hdegree : ∀ a, WeightedSliceDegree.SupportBound
      (fun i => (d.curveDegreeWeights i : ℝ)) ((n : ℝ) * (scale d).radius) (P a))
    (hpacket : Function.Surjective (fun a => fun j : Fin d.K =>
      JetGeometry.rationalCoefficientPacket d.curveJetWeights
        ((n : ℚ) * (scale d).radius) (FormalLogJet.formalJet (d.curveCenters j) (P a)))) :
    Function.Surjective (packetMap d n) := by
  intro y
  obtain ⟨a,ha⟩ := hpacket y
  exact ⟨⟨P a,hdegree a⟩,ha⟩

theorem actualMatrix_surjective_of_packetMap (n : ℕ)
    (hpacket : Function.Surjective (packetMap d n)) :
    Function.Surjective (actualMatrix d ((n : ℝ) * (scale d).radius)).mulVecLin := by
  have h := actualMatrix_surjective_of_formalPackets d
    ((n : ℚ) * (scale d).radius) (fun P : WeightedPolynomials d n => P.val)
    (fun P => by simpa only [Rat.cast_mul, Rat.cast_natCast] using P.property) hpacket
  have hc : (((n : ℚ) * (scale d).radius : ℚ) : ℝ) =
      (n : ℝ) * (scale d).radius := by push_cast; rfl
  exact hc ▸ h

theorem cofinal_actualMatrix_of_eventual_packets
    (hpacket : ∀ᶠ n : ℕ in atTop, Function.Surjective (packetMap d n))
    (L : ℝ) : ∃ H : ℝ, L ≤ H ∧ Function.Surjective (actualMatrix d H).mulVecLin := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp hpacket
  let n := max N (Nat.ceil (L / ((scale d).radius : ℝ)))
  have hR : (0 : ℝ) < (scale d).radius := by exact_mod_cast (scale d).radius_pos
  have hL : L ≤ (n : ℝ) * (scale d).radius := by
    apply (div_le_iff₀ hR).mp
    exact (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right N
      (Nat.ceil (L / ((scale d).radius : ℝ)))))
  exact ⟨(n : ℝ) * (scale d).radius, hL,
    actualMatrix_surjective_of_packetMap d n (hN n (le_max_left _ _))⟩

theorem globalInterpolation_of_eventual_packets
    (hpacket : ∀ ν : ℝ, 2 < ν → ∀ d : FixedData ν,
      ∀ᶠ n : ℕ in atTop, Function.Surjective (packetMap d n)) :
    GlobalInterpolationStatement := by
  intro ν hν d L
  exact cofinal_actualMatrix_of_eventual_packets d (hpacket ν hν d) L

end PiExponent.AdmissibleMatrixInterpolation

end

end OAI
end


namespace OAI.PiExponent
public def NumericalAmplenessStatement : Prop :=
  ∀ {X : AlgebraicGeometry.Scheme.{0}}
    (p : X ⟶ AlgebraicGeometry.Spec (CommRingCat.of ℂ)) [AlgebraicGeometry.IsProper p]
    (H L : PiExponentSeshadri.Geometry.LineBundle X),
    H.IsAmple → ∀ ε : ℝ, 0 < ε →
    (∀ C : NumericalAmpleness.IntegralCurve X,
      ε * (NumericalAmpleness.curveDegree p H C : ℝ) ≤
        (NumericalAmpleness.curveDegree p L C : ℝ)) →
    L.IsAmple
end OAI.PiExponent

namespace OAI.PiExponent
public def BlowupAmpleStatement : Prop :=
  ∀ {ν Λ D : ℝ} (d : AdmissibleParameters ν Λ D),
    ∃ a : ℕ, 1 < a ∧
      (((AdmissibleBlowupGeometry.A d).pow a).tensor (AdmissibleBlowupGeometry.J d)).IsAmple ∧
      ∃ ε : ℝ, 0 < ε ∧
        ∀ C : NumericalAmpleness.IntegralCurve (AdmissibleBlowupGeometry.blowup d),
          ε * (NumericalAmpleness.curveDegree (AdmissibleBlowupGeometry.structureMap d)
            (((AdmissibleBlowupGeometry.A d).pow a).tensor (AdmissibleBlowupGeometry.J d)) C : ℝ) ≤
          (NumericalAmpleness.curveDegree (AdmissibleBlowupGeometry.structureMap d)
            ((AdmissibleBlowupGeometry.A d).tensor (AdmissibleBlowupGeometry.J d)) C : ℝ)
end OAI.PiExponent


namespace OMA.R_arxiv_2208_13356_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
def H1 : Prop := OAI.PiExponent.NumericalAmplenessStatement
def H2 : Prop := OAI.PiExponent.CurveInequalityStatement → OAI.PiExponent.BlowupAmpleStatement
theorem main : H1 → H2 → OMA.R_arxiv_2208_13356_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h_numamp h_deg h_wgsb h_blow h_curve
  apply OAI.PiExponent.AdmissibleMatrixInterpolation.globalInterpolation_of_eventual_packets
  intro ν _ d
  obtain ⟨a, _, hH_ample, ε, hε_pos, hmargin⟩ := h_deg h_curve d
  have hample_interp : ((OAI.PiExponent.AdmissibleBlowupGeometry.A d).tensor
      (OAI.PiExponent.AdmissibleBlowupGeometry.J d)).IsAmple :=
    h_numamp (OAI.PiExponent.AdmissibleBlowupGeometry.structureMap d)
      (((OAI.PiExponent.AdmissibleBlowupGeometry.A d).pow a).tensor
        (OAI.PiExponent.AdmissibleBlowupGeometry.J d))
      ((OAI.PiExponent.AdmissibleBlowupGeometry.A d).tensor
        (OAI.PiExponent.AdmissibleBlowupGeometry.J d))
      hH_ample ε hε_pos hmargin
  have hample_blow :
      (OAI.PiExponent.BlowupJetSurjectivity.blowupBundle
        (OAI.PiExponent.AdmissibleBlowupGeometry.centerIdeal d)
        (OAI.PiExponent.AdmissibleBlowupGeometry.hyperplane d)).IsAmple :=
    OAI.PiExponent.AmpleIso.isAmple_of_sheaf_iso
      ((OAI.PiExponent.AdmissibleBlowupGeometry.A d).tensor
        (OAI.PiExponent.AdmissibleBlowupGeometry.J d))
      (OAI.PiExponent.BlowupJetSurjectivity.blowupBundle
        (OAI.PiExponent.AdmissibleBlowupGeometry.centerIdeal d)
        (OAI.PiExponent.AdmissibleBlowupGeometry.hyperplane d))
      (OAI.PiExponentSeshadri.Geometry.moduleTensorComm
        (OAI.PiExponent.AdmissibleBlowupGeometry.A d).sheaf
        (OAI.PiExponent.AdmissibleBlowupGeometry.J d).sheaf)
      hample_interp
  obtain ⟨Njet, hNjet⟩ := h_blow
    (OAI.PiExponent.AdmissibleBlowupGeometry.compactificationStructureMap d)
    (OAI.PiExponent.AdmissibleBlowupGeometry.centerIdeal d)
    (OAI.PiExponent.AdmissibleBlowupGeometry.hyperplane d)
    hample_blow
  have hjet : ∀ᶠ n : ℕ in Filter.atTop, Function.Surjective
      (OAI.PiExponent.BlowupJetSurjectivity.jetRestriction
        (OAI.PiExponent.AdmissibleBlowupGeometry.centerIdeal d)
        (OAI.PiExponent.AdmissibleBlowupGeometry.hyperplane d) n) :=
    Filter.eventually_atTop.mpr ⟨Njet, hNjet⟩
  obtain ⟨N, hN⟩ := h_wgsb d
  obtain ⟨e⟩ := OAI.PiExponent.AdmissibleMatrixInterpolation.actualFrame_exists d
  filter_upwards [hjet, Filter.eventually_ge_atTop N] with n hn hnN
  apply OAI.PiExponent.AdmissibleMatrixInterpolation.packetMap_surjective_of_family d n
    (OAI.PiExponent.AdmissibleJetPackets.sectionPolynomial d n e)
  · intro s
    exact hN n hnN e s
  · exact OAI.PiExponent.AdmissibleJetPackets.formalPackets_surjective_of_jetRestriction d n e hn
end OMA.R_arxiv_2208_13356_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
