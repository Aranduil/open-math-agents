import OMAReductions.R_mo_289562_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Proof of `OMA.R_mo_289562_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1.H2` (General Krull-dimension-1 theorem):
over a left fully bounded, left and right Noetherian ring `R`, if `1 ≤ n` and every simple left
`R`-module has projective dimension at most `n`, then every cyclic right `R`-module `Rᵐᵒᵖ ⧸ J`
has finite projective dimension (in fact at most `n`).

Proof outline:
1. Suppose `leftGlobalDim R > n`. By Auslander's cyclic theorem, some finitely generated left
   `R`-module has projective dimension `> n`. By left Noetherianity, pick a maximal annihilator
   two-sided ideal `P` among finitely generated left `R`-modules with projective dimension `> n`.
2. Show `P` is a prime two-sided ideal, so `Rbar := R ⧸ P` is a prime left and right Noetherian
   ring. By left FBN and maximality of `P`, every essential left ideal `E` of `Rbar` satisfies
   `pd_R(Rbar ⧸ E) ≤ n`, and hence every finitely generated `Rbar`-torsion module has `pd_R ≤ n`.
3. Modding out the `Rbar`-torsion submodule of the witness `M₀` and taking a maximal essential
   independent sum of submodules isomorphic to left ideals of `Rbar` forces `pd_R(Rbar) > n`.
4. By left character duality and Auslander's cyclic theorem on `Rᵐᵒᵖ`, there exist a right ideal
   `J` and `k > n` with `Ext^k_{Rᵐᵒᵖ}(Rᵐᵒᵖ ⧸ J, LeftCharDual R Rbar) ≠ 0`.
5. Take a finitely generated free resolution `F_•` of `Rᵐᵒᵖ ⧸ J` over `Rᵐᵒᵖ`. The homology
   `T := H_k(F_• ⊗_R Rbar)` is a nonzero finitely generated right `Rbar`-module on which right
   multiplication by every regular element `c ∈ Rbar` is bijective (using `pd_R(Rbar ⧸ Rbar c) ≤ n`).
6. Using Goldie's regular-element theorem and the right Ore condition on `Rbar`, embed `Rbar` into
   a finite power `T^m` and use the ascending chain `e_0, e_1, ...` to show every regular element
   of `Rbar` has a left inverse. Hence `Rbar` is semisimple Artinian (finite length over `R`),
   giving `pd_R(Rbar) ≤ n`, contradiction.
7. Therefore `leftGlobalDim R ≤ n`, and opposite character duality gives `projDim Rᵐᵒᵖ (Rᵐᵒᵖ ⧸ J) ≤ n`.
-/

namespace OMA.P_mo_289562_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2

open CategoryTheory CategoryTheory.Abelian OMA.S_mo_289562

section ProjDimBridge

private lemma projDim_le_iff {R : Type} [Ring R] (M : ModuleCat.{0} R) (n : ℕ) :
    projDim R M ≤ (n : ℕ∞) ↔ HasProjectiveDimensionLE M n := by
  rw [HasProjectiveDimensionLE, hasProjectiveDimensionLT_iff]
  unfold projDim
  constructor
  · intro h i hi N e
    by_contra hne
    have hnt : Nontrivial (Ext.{0} M N i) := ⟨e, 0, hne⟩
    have hle : (i : ℕ∞) ≤ (n : ℕ∞) := by
      have h1 : (i : ℕ∞) ≤ ⨆ (_ : Nontrivial (Ext.{0} M N i)), (i : ℕ∞) :=
        le_iSup (fun (_ : Nontrivial (Ext.{0} M N i)) => (i : ℕ∞)) hnt
      have h2 : (⨆ (_ : Nontrivial (Ext.{0} M N i)), (i : ℕ∞)) ≤
          ⨆ (k : ℕ) (_ : Nontrivial (Ext.{0} M N k)), (k : ℕ∞) :=
        le_iSup (fun k : ℕ => ⨆ (_ : Nontrivial (Ext.{0} M N k)), (k : ℕ∞)) i
      have h3 : (⨆ (k : ℕ) (_ : Nontrivial (Ext.{0} M N k)), (k : ℕ∞)) ≤
          ⨆ (N : ModuleCat.{0} R) (k : ℕ) (_ : Nontrivial (Ext.{0} M N k)), (k : ℕ∞) :=
        le_iSup (fun N : ModuleCat.{0} R =>
          ⨆ (k : ℕ) (_ : Nontrivial (Ext.{0} M N k)), (k : ℕ∞)) N
      exact le_trans (le_trans (le_trans h1 h2) h3) h
    have hin : i ≤ n := Nat.cast_le.mp hle
    omega
  · intro h
    refine iSup_le fun N => iSup_le fun k => iSup_le fun hnt => ?_
    by_contra hgt
    have hlt : n < k := by
      rw [Nat.cast_le] at hgt
      omega
    obtain ⟨a, b, hab⟩ := hnt
    exact hab ((h k hlt a).trans (h k hlt b).symm)

private lemma leftGlobalDim_le_iff_forall_hasInjectiveDimensionLE {R : Type} [Ring R] (d : ℕ) :
    leftGlobalDim R ≤ (d : ℕ∞) ↔ ∀ Y : ModuleCat.{0} R, HasInjectiveDimensionLE Y d := by
  unfold leftGlobalDim
  constructor
  · intro h Y
    rw [HasInjectiveDimensionLE, hasInjectiveDimensionLT_iff]
    intro i hi X e
    have hX : HasProjectiveDimensionLE X d :=
      (projDim_le_iff X d).mp (le_trans (le_iSup (projDim R) X) h)
    exact e.eq_zero_of_hasProjectiveDimensionLT (d + 1) hi
  · intro h
    refine iSup_le fun X => ?_
    rw [projDim_le_iff, HasProjectiveDimensionLE, hasProjectiveDimensionLT_iff]
    intro i hi Y e
    have hY : HasInjectiveDimensionLE Y d := h Y
    exact e.eq_zero_of_hasInjectiveDimensionLT (d + 1) hi

private lemma shortExact_submodule (R : Type) [Ring R] {M : Type} [AddCommGroup M] [Module R M]
    (N : Submodule R M) :
    (ShortComplex.moduleCatMk N.subtype N.mkQ (by ext x; simp)).ShortExact := by
  refine ModuleCat.shortComplex_shortExact _ ?_ (Submodule.injective_subtype N)
    (Submodule.mkQ_surjective N)
  change Function.Exact N.subtype N.mkQ
  rw [LinearMap.exact_iff, Submodule.ker_mkQ, Submodule.range_subtype]

private lemma hasProjectiveDimensionLE_of_isFiniteLength {R : Type} [Ring R] (n : ℕ)
    (hsimp : ∀ (S : Type) [AddCommGroup S] [Module R S] [IsSimpleModule R S],
      projDim R (ModuleCat.of R S) ≤ (n : ℕ∞))
    {M : Type} [AddCommGroup M] [Module R M] (hfl : IsFiniteLength R M) :
    HasProjectiveDimensionLE (ModuleCat.of R M) n := by
  induction hfl with
  | @of_subsingleton M _ _ _ =>
    have : CategoryTheory.Projective (ModuleCat.of R M) :=
      ⟨fun f _ _ => ⟨0, by ext x; rw [Subsingleton.elim x 0]; simp⟩⟩
    exact hasProjectiveDimensionLT_of_ge (ModuleCat.of R M) 1 (n + 1) (Nat.succ_le_succ (Nat.zero_le n))
  | @of_simple_quotient M _ _ N _ _ ih =>
    have hS : (ShortComplex.moduleCatMk N.subtype N.mkQ (by ext x; simp)).ShortExact :=
      shortExact_submodule R N
    have hQ : HasProjectiveDimensionLE (ModuleCat.of R (M ⧸ N)) n :=
      (projDim_le_iff (ModuleCat.of R (M ⧸ N)) n).mp (hsimp (M ⧸ N))
    exact hS.hasProjectiveDimensionLT_X₂ (n + 1) ih hQ

private lemma hasProjectiveDimensionLE_of_retract {R : Type} [Ring R]
    {A B : ModuleCat.{0} R} (ι : A ⟶ B) (ρ : B ⟶ A) (h : ι ≫ ρ = 𝟙 A) (m : ℕ)
    [HasProjectiveDimensionLE B m] :
    HasProjectiveDimensionLE A m := by
  rw [HasProjectiveDimensionLE, hasProjectiveDimensionLT_iff]
  intro i hi N e
  let _ : HasExt.{0} (ModuleCat.{0} R) := hasExt_of_enoughProjectives.{0} (ModuleCat.{0} R)
  have h0 : (Ext.mk₀ ρ).comp e (zero_add i) = 0 :=
    ((Ext.mk₀ ρ).comp e (zero_add i)).eq_zero_of_hasProjectiveDimensionLT (m + 1) hi
  have hcomp : (Ext.mk₀ ι).comp ((Ext.mk₀ ρ).comp e (zero_add i)) (zero_add i) = e := by
    rw [← Ext.comp_assoc (Ext.mk₀ ι) (Ext.mk₀ ρ) e (zero_add 0) (zero_add i) (zero_add i),
      Ext.mk₀_comp_mk₀, h, Ext.mk₀_id_comp]
  rw [h0, Ext.comp_zero] at hcomp
  exact hcomp.symm

private lemma hasProjectiveDimensionLE_of_linearEquiv {R : Type} [Ring R]
    {A B : Type} [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    (e : A ≃ₗ[R] B) (m : ℕ) [HasProjectiveDimensionLE (ModuleCat.of R B) m] :
    HasProjectiveDimensionLE (ModuleCat.of R A) m :=
  hasProjectiveDimensionLE_of_retract
    (ModuleCat.ofHom e.toLinearMap) (ModuleCat.ofHom e.symm.toLinearMap)
    (by apply ModuleCat.hom_ext; apply LinearMap.ext; intro x; simp) m

private lemma hasProjectiveDimensionLE_prod {R : Type} [Ring R]
    {A B : Type} [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B] (m : ℕ)
    (hA : HasProjectiveDimensionLE (ModuleCat.of R A) m)
    (hB : HasProjectiveDimensionLE (ModuleCat.of R B) m) :
    HasProjectiveDimensionLE (ModuleCat.of R (A × B)) m := by
  let S : ShortComplex (ModuleCat.{0} R) :=
    ModuleCat.shortComplexOfCompEqZero (LinearMap.inl R A B) (LinearMap.snd R A B) (by ext x; simp)
  have hS : S.ShortExact := by
    refine ModuleCat.shortComplex_shortExact S ?_ LinearMap.inl_injective
      (fun b => ⟨(0, b), rfl⟩)
    intro ⟨a, b⟩
    simp only [LinearMap.snd_apply, Set.mem_range, LinearMap.inl_apply]
    constructor
    · intro hb; exact ⟨a, Prod.ext rfl hb.symm⟩
    · rintro ⟨a', h⟩; exact (Prod.mk.inj h).2.symm
  exact hS.hasProjectiveDimensionLT_X₂ (m + 1) hA hB

private lemma hasProjectiveDimensionLE_X₁_of_shortExact {R : Type} [Ring R]
    {S : ShortComplex (ModuleCat.{0} R)} (hS : S.ShortExact) (m : ℕ)
    (h₂ : HasProjectiveDimensionLE S.X₂ m)
    (h₃ : HasProjectiveDimensionLE S.X₃ m) :
    HasProjectiveDimensionLE S.X₁ m := by
  have h₃' : HasProjectiveDimensionLT S.X₃ (m + 2) :=
    hasProjectiveDimensionLT_of_ge S.X₃ (m + 1) (m + 2) (Nat.le_succ (m + 1))
  exact hS.hasProjectiveDimensionLT_X₁ (m + 1) h₂ h₃'

end ProjDimBridge

section AuslanderCyclic

private lemma injective_of_cyclic_ext1 (R : Type) [Ring R] (N : ModuleCat.{0} R)
    (h : ∀ I : Submodule R R,
      letI : HasExt.{0} (ModuleCat.{0} R) := hasExt_of_enoughProjectives.{0} (ModuleCat.{0} R)
      Subsingleton (Ext.{0} (ModuleCat.of R (R ⧸ I)) N 1)) :
    CategoryTheory.Injective N := by
  let _ : HasExt.{0} (ModuleCat.{0} R) := hasExt_of_enoughProjectives.{0} (ModuleCat.{0} R)
  have hBaer : Module.Baer R N := by
    intro I g
    let S := ShortComplex.moduleCatMk I.subtype I.mkQ (by ext x; simp)
    have hS : S.ShortExact := shortExact_submodule R I
    have hsub1 : Subsingleton (Ext.{0} S.X₃ N 1) := h I
    let x₁ : Ext.{0} S.X₁ N 0 := Ext.mk₀ (ModuleCat.ofHom g)
    have hx₁ : hS.extClass.comp x₁ (add_zero 1) = 0 := Subsingleton.elim _ 0
    obtain ⟨x₂, hx₂⟩ := Ext.contravariant_sequence_exact₁ hS N x₁ (add_zero 1) hx₁
    let g' : R →ₗ[R] N := (Ext.homEquiv₀ x₂).hom
    refine ⟨g', fun r hr => ?_⟩
    have hcomp : S.f ≫ Ext.homEquiv₀ x₂ = ModuleCat.ofHom g := by
      apply Ext.homEquiv₀.symm.injective
      have h1 : Ext.homEquiv₀.symm (S.f ≫ Ext.homEquiv₀ x₂) =
          (Ext.mk₀ S.f).comp (Ext.mk₀ (Ext.homEquiv₀ x₂)) (zero_add 0) := by
        rw [Ext.mk₀_comp_mk₀]; rfl
      rw [h1, Ext.mk₀_homEquiv₀_apply, hx₂]
      rfl
    exact LinearMap.congr_fun (ModuleCat.hom_ext_iff.mp hcomp) ⟨r, hr⟩
  have : Module.Injective R N := hBaer.injective
  exact Module.injective_object_of_injective_module R N

private lemma subsingleton_ext_of_cyclic (R : Type) [Ring R] :
    ∀ (n : ℕ) (N : ModuleCat.{0} R),
      (∀ (I : Submodule R R) (k : ℕ), n < k →
        letI : HasExt.{0} (ModuleCat.{0} R) := hasExt_of_enoughProjectives.{0} (ModuleCat.{0} R)
        Subsingleton (Ext.{0} (ModuleCat.of R (R ⧸ I)) N k)) →
      ∀ (M : ModuleCat.{0} R) (k : ℕ), n < k →
        letI : HasExt.{0} (ModuleCat.{0} R) := hasExt_of_enoughProjectives.{0} (ModuleCat.{0} R)
        Subsingleton (Ext.{0} M N k) := by
  intro n
  induction n with
  | zero =>
    intro N hN M k hk
    let _ : HasExt.{0} (ModuleCat.{0} R) := hasExt_of_enoughProjectives.{0} (ModuleCat.{0} R)
    have : CategoryTheory.Injective N := injective_of_cyclic_ext1 R N (fun I => hN I 1 Nat.zero_lt_one)
    cases k with
    | zero => omega
    | succ m => exact Ext.subsingleton_of_injective M N m
  | succ n ih =>
    intro N hN
    let _ : HasExt.{0} (ModuleCat.{0} R) := hasExt_of_enoughProjectives.{0} (ModuleCat.{0} R)
    obtain ⟨pres⟩ := EnoughInjectives.presentation N
    let E : ModuleCat.{0} R := pres.J
    have : CategoryTheory.Injective E := pres.injective
    let f : N ⟶ E := pres.f
    have : Mono f := pres.mono
    have injf : Function.Injective f.hom := (ModuleCat.mono_iff_injective f).mp ‹_›
    let S : ShortComplex (ModuleCat.{0} R) :=
      ModuleCat.shortComplexOfCompEqZero _ _ f.hom.exact_map_mkQ_range.linearMap_comp_eq_zero
    have exactS : S.ShortExact := ModuleCat.shortComplex_shortExact S
      f.hom.exact_map_mkQ_range injf (Submodule.mkQ_surjective _)
    have hC_cyclic : ∀ (I : Submodule R R) (k : ℕ), n < k →
        Subsingleton (Ext.{0} (ModuleCat.of R (R ⧸ I)) S.X₃ k) := by
      intro I k hk
      refine subsingleton_of_forall_eq 0 fun x₃ => ?_
      have hsubN : Subsingleton (Ext.{0} (ModuleCat.of R (R ⧸ I)) S.X₁ (k + 1)) :=
        hN I (k + 1) (Nat.succ_lt_succ hk)
      have hx₃ : x₃.comp exactS.extClass rfl = 0 := Subsingleton.elim _ 0
      obtain ⟨x₂, hx₂⟩ := Ext.covariant_sequence_exact₃ (ModuleCat.of R (R ⧸ I)) exactS x₃ rfl hx₃
      cases k with
      | zero => omega
      | succ m =>
        have hx₂0 : x₂ = 0 := Ext.eq_zero_of_injective x₂
        rw [← hx₂, hx₂0, Ext.zero_comp]
    have hC_all := ih S.X₃ hC_cyclic
    intro M k hk
    cases k with
    | zero => omega
    | succ k₀ =>
      have hk₀ : n < k₀ := Nat.lt_of_succ_lt_succ hk
      refine subsingleton_of_forall_eq 0 fun x₁ => ?_
      have hx₁ : x₁.comp (Ext.mk₀ S.f) (add_zero (k₀ + 1)) = 0 := Ext.eq_zero_of_injective _
      obtain ⟨x₃, hx₃⟩ := Ext.covariant_sequence_exact₁ M exactS x₁ hx₁ rfl
      have hsubC : Subsingleton (Ext.{0} M S.X₃ k₀) := hC_all M k₀ hk₀
      have hx₃0 : x₃ = 0 := Subsingleton.elim x₃ 0
      rw [← hx₃, hx₃0, Ext.zero_comp]

private lemma leftGlobalDim_le_of_cyclic {R : Type} [Ring R] (n : ℕ)
    (hcyc : ∀ I : Submodule R R, HasProjectiveDimensionLE (ModuleCat.of R (R ⧸ I)) n) :
    leftGlobalDim R ≤ (n : ℕ∞) := by
  refine iSup_le fun M => iSup_le fun N => iSup_le fun k => iSup_le fun hnt => ?_
  by_contra hlt
  have hnk : n < k := by
    by_contra hle
    exact hlt (Nat.cast_le.mpr (Nat.le_of_not_lt hle))
  have hsub := subsingleton_ext_of_cyclic R n N
    (fun I j hj => by
      have := hcyc I
      let _ : HasExt.{0} (ModuleCat.{0} R) := hasExt_of_enoughProjectives.{0} (ModuleCat.{0} R)
      exact HasProjectiveDimensionLT.subsingleton (ModuleCat.of R (R ⧸ I)) (n + 1) j hj N)
    M k hnk
  exact not_subsingleton_iff_nontrivial.mpr hnt hsub

end AuslanderCyclic

section OpCharDual

private structure OpCharDual (R : Type) [Ring R] (M : Type) [AddCommGroup M] [Module Rᵐᵒᵖ M] : Type where
  toChar : CharacterModule M

namespace OpCharDual

variable {R : Type} [Ring R] {M N P : Type}
  [AddCommGroup M] [Module Rᵐᵒᵖ M] [AddCommGroup N] [Module Rᵐᵒᵖ N] [AddCommGroup P] [Module Rᵐᵒᵖ P]

private lemma ext {c₁ c₂ : OpCharDual R M} (h : ∀ m, c₁.toChar m = c₂.toChar m) : c₁ = c₂ := by
  cases c₁; cases c₂; congr; exact CharacterModule.ext (A := M) h

private instance : AddCommGroup (OpCharDual R M) where
  add c₁ c₂ := ⟨c₁.toChar + c₂.toChar⟩
  zero := ⟨0⟩
  neg c := ⟨-c.toChar⟩
  nsmul n c := ⟨n • c.toChar⟩
  zsmul n c := ⟨n • c.toChar⟩
  add_assoc a b c := ext fun m => add_assoc _ _ _
  zero_add a := ext fun m => zero_add _
  add_zero a := ext fun m => add_zero _
  nsmul_zero a := ext fun m => by
    change ((0 : ℕ) • a.toChar) m = (0 : CharacterModule M) m
    rw [zero_smul]
  nsmul_succ n a := ext fun m => by
    change ((n + 1) • a.toChar) m = (n • a.toChar) m + a.toChar m
    rw [add_smul, one_smul]; rfl
  zsmul_zero' a := ext fun m => by
    change ((0 : ℤ) • a.toChar) m = (0 : CharacterModule M) m
    rw [zero_smul]
  zsmul_succ' n a := ext fun m => by
    change ((Int.ofNat n.succ) • a.toChar) m = ((Int.ofNat n) • a.toChar) m + a.toChar m
    rw [Int.ofNat_eq_natCast, Nat.cast_succ, add_smul, one_smul]; rfl
  zsmul_neg' n a := ext fun m => by
    change ((Int.negSucc n) • a.toChar) m = -(((Int.ofNat n.succ) • a.toChar) m)
    rw [Int.negSucc_eq, neg_smul, Int.ofNat_eq_natCast, Nat.cast_succ]; rfl
  neg_add_cancel a := ext fun m => neg_add_cancel _
  add_comm a b := ext fun m => add_comm _ _

private instance : Module R (OpCharDual R M) where
  smul r c :=
    ⟨{ toFun := fun m => c.toChar (MulOpposite.op r • m)
       map_zero' := by simp
       map_add' := fun x y => by rw [smul_add, map_add] }⟩
  one_smul c := ext fun m => by
    change c.toChar (MulOpposite.op (1 : R) • m) = c.toChar m
    simp
  mul_smul r₁ r₂ c := ext fun m => by
    change c.toChar (MulOpposite.op (r₁ * r₂) • m) =
      c.toChar (MulOpposite.op r₂ • (MulOpposite.op r₁ • m))
    rw [MulOpposite.op_mul, mul_smul]
  smul_zero _ := ext fun _ => rfl
  smul_add _ _ _ := ext fun _ => rfl
  add_smul r₁ r₂ c := ext fun m => by
    change c.toChar (MulOpposite.op (r₁ + r₂) • m) =
      c.toChar (MulOpposite.op r₁ • m) + c.toChar (MulOpposite.op r₂ • m)
    rw [MulOpposite.op_add, add_smul, map_add]
  zero_smul c := ext fun m => by
    change c.toChar (MulOpposite.op (0 : R) • m) = 0
    simp

private def map (f : M →ₗ[Rᵐᵒᵖ] N) : OpCharDual R N →ₗ[R] OpCharDual R M where
  toFun c := ⟨c.toChar.comp f.toAddMonoidHom⟩
  map_add' _ _ := ext fun _ => rfl
  map_smul' r c := ext fun m => by
    change c.toChar (MulOpposite.op r • f m) = c.toChar (f (MulOpposite.op r • m))
    rw [LinearMap.map_smul]

private lemma map_comp (f : M →ₗ[Rᵐᵒᵖ] N) (g : N →ₗ[Rᵐᵒᵖ] P) :
    map (g.comp f) = (map f).comp (map g) := by
  apply LinearMap.ext; intro c; exact ext fun _ => rfl

private lemma map_injective_of_surjective (f : M →ₗ[Rᵐᵒᵖ] N) (hf : Function.Surjective f) :
    Function.Injective (map f) := by
  intro c₁ c₂ h
  refine ext fun n => ?_
  obtain ⟨m, rfl⟩ := hf n
  exact congrArg (fun d : OpCharDual R M => d.toChar m) h

private lemma map_surjective_of_injective (f : M →ₗ[Rᵐᵒᵖ] N) (hf : Function.Injective f) :
    Function.Surjective (map f) := by
  intro c
  obtain ⟨d, hd⟩ := (Module.Baer.of_divisible (AddCircle (1 : ℚ))).extension_property_addMonoidHom
    f.toAddMonoidHom hf c.toChar
  exact ⟨⟨d⟩, ext fun m => congrArg (fun g : M →+ AddCircle (1 : ℚ) => g m) hd⟩

private lemma map_exact_of_shortExact (f : M →ₗ[Rᵐᵒᵖ] N) (g : N →ₗ[Rᵐᵒᵖ] P)
    (hg : Function.Surjective g) (hex : Function.Exact f g) :
    Function.Exact (map g) (map f) := by
  intro c
  constructor
  · intro hfc
    have hvan : ∀ n, g n = 0 → c.toChar n = 0 := by
      intro n hn
      obtain ⟨m, rfl⟩ := (hex n).mp hn
      exact congrArg (fun d : OpCharDual R M => d.toChar m) hfc
    let liftFun : P → AddCircle (1 : ℚ) := fun p => c.toChar (Classical.choose (hg p))
    have hlift : ∀ n, liftFun (g n) = c.toChar n := by
      intro n
      have hspec : g (Classical.choose (hg (g n))) = g n := Classical.choose_spec (hg (g n))
      have hsub : g (Classical.choose (hg (g n)) - n) = 0 := by rw [map_sub, hspec, sub_self]
      have h0 := hvan _ hsub
      rw [map_sub, sub_eq_zero] at h0
      exact h0
    let cP : OpCharDual R P :=
      ⟨{ toFun := liftFun
         map_zero' := by
           have := hlift 0
           rw [map_zero, map_zero] at this
           exact this
         map_add' := fun p₁ p₂ => by
           obtain ⟨n₁, rfl⟩ := hg p₁
           obtain ⟨n₂, rfl⟩ := hg p₂
           rw [← map_add, hlift, hlift, hlift, map_add] }⟩
    exact ⟨cP, ext fun n => hlift n⟩
  · rintro ⟨d, rfl⟩
    refine ext fun m => ?_
    change d.toChar (g (f m)) = 0
    have h0 : g (f m) = 0 := (hex (f m)).mpr ⟨m, rfl⟩
    rw [h0, map_zero]

private def obj (M : ModuleCat.{0} Rᵐᵒᵖ) : ModuleCat.{0} R :=
  ModuleCat.of R (OpCharDual R M)

private lemma shortExact_dual (S : ShortComplex (ModuleCat.{0} Rᵐᵒᵖ)) (hS : S.ShortExact) :
    (ModuleCat.shortComplexOfCompEqZero (map S.g.hom) (map S.f.hom) (by
      rw [← map_comp]
      apply LinearMap.ext
      intro c
      refine ext fun m => ?_
      change c.toChar (S.g (S.f m)) = 0
      rw [S.moduleCat_zero_apply, map_zero])).ShortExact := by
  have hex : Function.Exact S.f.hom S.g.hom :=
    (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact S).mp hS.exact
  have hinj : Function.Injective S.f.hom := hS.moduleCat_injective_f
  have hsurj : Function.Surjective S.g.hom := hS.moduleCat_surjective_g
  exact ModuleCat.shortComplex_shortExact _
    (map_exact_of_shortExact S.f.hom S.g.hom hsurj hex)
    (map_injective_of_surjective S.g.hom hsurj)
    (map_surjective_of_injective S.f.hom hinj)

private structure LeftDual (R : Type) [Ring R] (Q : Type) [AddCommGroup Q] [Module R Q] : Type where
  toChar : CharacterModule Q

private lemma LeftDual.ext {Q : Type} [AddCommGroup Q] [Module R Q] {c₁ c₂ : LeftDual R Q}
    (h : ∀ q, c₁.toChar q = c₂.toChar q) : c₁ = c₂ := by
  cases c₁; cases c₂; congr; exact CharacterModule.ext (A := Q) h

private instance {Q : Type} [AddCommGroup Q] [Module R Q] : AddCommGroup (LeftDual R Q) where
  add c₁ c₂ := ⟨c₁.toChar + c₂.toChar⟩
  zero := ⟨0⟩
  neg c := ⟨-c.toChar⟩
  nsmul n c := ⟨n • c.toChar⟩
  zsmul n c := ⟨n • c.toChar⟩
  add_assoc a b c := LeftDual.ext fun q => add_assoc _ _ _
  zero_add a := LeftDual.ext fun q => zero_add _
  add_zero a := LeftDual.ext fun q => add_zero _
  nsmul_zero a := LeftDual.ext fun q => by
    change ((0 : ℕ) • a.toChar) q = (0 : CharacterModule Q) q
    rw [zero_smul]
  nsmul_succ n a := LeftDual.ext fun q => by
    change ((n + 1) • a.toChar) q = (n • a.toChar) q + a.toChar q
    rw [add_smul, one_smul]; rfl
  zsmul_zero' a := LeftDual.ext fun q => by
    change ((0 : ℤ) • a.toChar) q = (0 : CharacterModule Q) q
    rw [zero_smul]
  zsmul_succ' n a := LeftDual.ext fun q => by
    change ((Int.ofNat n.succ) • a.toChar) q = ((Int.ofNat n) • a.toChar) q + a.toChar q
    rw [Int.ofNat_eq_natCast, Nat.cast_succ, add_smul, one_smul]; rfl
  zsmul_neg' n a := LeftDual.ext fun q => by
    change ((Int.negSucc n) • a.toChar) q = -(((Int.ofNat n.succ) • a.toChar) q)
    rw [Int.negSucc_eq, neg_smul, Int.ofNat_eq_natCast, Nat.cast_succ]; rfl
  neg_add_cancel a := LeftDual.ext fun q => neg_add_cancel _
  add_comm a b := LeftDual.ext fun q => add_comm _ _

private instance {Q : Type} [AddCommGroup Q] [Module R Q] : Module Rᵐᵒᵖ (LeftDual R Q) where
  smul a c :=
    ⟨{ toFun := fun q => c.toChar (a.unop • q)
       map_zero' := by simp
       map_add' := fun x y => by rw [smul_add, map_add] }⟩
  one_smul c := LeftDual.ext fun q => by
    change c.toChar ((1 : Rᵐᵒᵖ).unop • q) = c.toChar q
    simp
  mul_smul a b c := LeftDual.ext fun q => by
    change c.toChar ((a * b).unop • q) = c.toChar (b.unop • (a.unop • q))
    rw [MulOpposite.unop_mul, mul_smul]
  smul_zero _ := LeftDual.ext fun _ => rfl
  smul_add _ _ _ := LeftDual.ext fun _ => rfl
  add_smul a b c := LeftDual.ext fun q => by
    change c.toChar ((a + b).unop • q) = c.toChar (a.unop • q) + c.toChar (b.unop • q)
    rw [MulOpposite.unop_add, add_smul, map_add]
  zero_smul c := LeftDual.ext fun q => by
    change c.toChar ((0 : Rᵐᵒᵖ).unop • q) = 0
    simp

private lemma injective_of_projective (P : ModuleCat.{0} Rᵐᵒᵖ) [Projective P] :
    Injective (obj P) := by
  have hP : Module.Projective Rᵐᵒᵖ P := inferInstance
  rw [← Module.injective_iff_injective_object]
  refine ⟨fun {Q₁ Q₂} _ _ _ _ ι hι f => ?_⟩
  let fT : P →ₗ[Rᵐᵒᵖ] LeftDual R Q₁ :=
    { toFun := fun p =>
        ⟨{ toFun := fun q => (f q).toChar p
           map_zero' := by rw [map_zero]; rfl
           map_add' := fun x y => by rw [map_add]; rfl }⟩
      map_add' := fun p₁ p₂ => LeftDual.ext fun q => by
        change (f q).toChar (p₁ + p₂) = (f q).toChar p₁ + (f q).toChar p₂
        rw [map_add]
      map_smul' := fun a p => LeftDual.ext fun q => by
        change (f q).toChar (a • p) = (f (a.unop • q)).toChar p
        rw [LinearMap.map_smul]
        change (f q).toChar (a • p) = (f q).toChar (MulOpposite.op a.unop • p)
        simp }
  let ιDual : LeftDual R Q₂ →ₗ[Rᵐᵒᵖ] LeftDual R Q₁ :=
    { toFun := fun c => ⟨c.toChar.comp ι.toAddMonoidHom⟩
      map_add' := fun _ _ => LeftDual.ext fun _ => rfl
      map_smul' := fun a c => LeftDual.ext fun q => by
        change c.toChar (a.unop • ι q) = c.toChar (ι (a.unop • q))
        rw [LinearMap.map_smul] }
  have hsurj : Function.Surjective ιDual := by
    intro c
    obtain ⟨d, hd⟩ := (Module.Baer.of_divisible (AddCircle (1 : ℚ))).extension_property_addMonoidHom
      ι.toAddMonoidHom hι c.toChar
    exact ⟨⟨d⟩, LeftDual.ext fun q => congrArg (fun g : Q₁ →+ AddCircle (1 : ℚ) => g q) hd⟩
  obtain ⟨gT, hgT⟩ := Module.projective_lifting_property ιDual fT hsurj
  refine ⟨{ toFun := fun q₂ =>
              ⟨{ toFun := fun p => (gT p).toChar q₂
                 map_zero' := by
                   change (gT 0).toChar q₂ = 0
                   rw [map_zero]; rfl
                 map_add' := fun p₁ p₂ => by
                   change (gT (p₁ + p₂)).toChar q₂ = (gT p₁).toChar q₂ + (gT p₂).toChar q₂
                   rw [map_add]; rfl }⟩
            map_add' := fun x y => ext fun p => map_add (gT p).toChar x y
            map_smul' := fun r q₂ => ext fun p => by
              change (gT p).toChar (r • q₂) = (gT (MulOpposite.op r • p)).toChar q₂
              have h1 : gT (MulOpposite.op r • p) = MulOpposite.op r • gT p :=
                map_smul gT (MulOpposite.op r) p
              rw [h1]
              change (gT p).toChar (r • q₂) = (gT p).toChar ((MulOpposite.op r).unop • q₂)
              simp }, ?_⟩
  intro q₁
  refine ext fun p => ?_
  have h1 := LinearMap.congr_fun hgT p
  exact congrArg (fun d : LeftDual R Q₁ => d.toChar q₁) h1

private lemma eq_sum_single {A : Type} [Ring A] {m : ℕ} (v : Fin m → A) :
    ∑ j : Fin m, v j • Pi.single j (1 : A) = v := by
  ext i
  simp [Finset.sum_apply, Pi.single_apply]

private lemma exists_retract_one_of_injective_opCharDual {R : Type} [Ring R]
    {M : Type} [AddCommGroup M] [Module Rᵐᵒᵖ M] {m : ℕ}
    (π : (Fin m → Rᵐᵒᵖ) →ₗ[Rᵐᵒᵖ] M) (hπ : Function.Surjective π)
    (hInj : Injective (obj (ModuleCat.of Rᵐᵒᵖ M)))
    (y : LinearMap.ker π) :
    ∃ u : (Fin m → Rᵐᵒᵖ) →ₗ[Rᵐᵒᵖ] LinearMap.ker π, u y.1 = y := by
  let L := LinearMap.ker π
  have hBaer : Module.Baer R (OpCharDual R M) :=
    Module.Baer.iff_injective.mpr ((Module.injective_iff_injective_object R _).mpr hInj)
  let Φ : (Fin m → L) →+ L :=
    { toFun := fun z => ∑ j : Fin m, y.1 j • z j
      map_zero' := by simp
      map_add' := fun z₁ z₂ => by simp [smul_add, Finset.sum_add_distrib] }
  suffices hy : y ∈ Φ.range by
    obtain ⟨z, hz⟩ := hy
    refine ⟨{ toFun := fun v => ∑ j : Fin m, v j • z j
              map_add' := fun v₁ v₂ => by simp [add_smul, Finset.sum_add_distrib]
              map_smul' := fun a v => by
                simp only [Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum, RingHom.id_apply] }, hz⟩
  by_contra hnot
  let Q := L ⧸ Φ.range
  have hqne : (QuotientAddGroup.mk y : Q) ≠ 0 := by
    intro h0
    rw [QuotientAddGroup.eq_zero_iff] at h0
    exact hnot h0
  obtain ⟨ψ, hψ⟩ := CharacterModule.exists_character_apply_ne_zero_of_ne_zero hqne
  let φ : CharacterModule L := ψ.comp (QuotientAddGroup.mk' Φ.range)
  have hφy : φ y ≠ 0 := hψ
  have hφvan : ∀ w ∈ Φ.range, φ w = 0 := by
    intro w hw
    change ψ (QuotientAddGroup.mk w) = 0
    have h0 : (QuotientAddGroup.mk w : Q) = 0 := (QuotientAddGroup.eq_zero_iff w).mpr hw
    rw [h0, map_zero]
  obtain ⟨φext, hφext⟩ :=
    (Module.Baer.of_divisible (AddCircle (1 : ℚ))).extension_property_addMonoidHom
      L.subtype.toAddMonoidHom L.injective_subtype φ
  let φtilde : OpCharDual R (Fin m → Rᵐᵒᵖ) := ⟨φext⟩
  have hφtilde_L : ∀ z : L, φtilde.toChar z.1 = φ z := fun z =>
    congrArg (fun g : L →+ AddCircle (1 : ℚ) => g z) hφext
  let I : Ideal R := Ideal.span (Set.range fun j : Fin m => (y.1 j).unop)
  have hI_van : ∀ (r : R), r ∈ I → ∀ z : L, φtilde.toChar (MulOpposite.op r • z.1) = 0 := by
    intro r hr z
    rw [Submodule.mem_span_range_iff_exists_fun] at hr
    obtain ⟨c, rfl⟩ := hr
    have hmem : MulOpposite.op (∑ j : Fin m, c j • (y.1 j).unop) • z ∈ Φ.range := by
      refine ⟨fun j => MulOpposite.op (c j) • z, ?_⟩
      change ∑ j : Fin m, y.1 j • (MulOpposite.op (c j) • z) = _
      have hop : MulOpposite.op (∑ j : Fin m, c j • (y.1 j).unop) =
          ∑ j : Fin m, MulOpposite.op (c j • (y.1 j).unop) :=
        map_sum MulOpposite.opAddEquiv _ _
      rw [hop, Finset.sum_smul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [smul_eq_mul, MulOpposite.op_mul, MulOpposite.op_unop, mul_smul]
    have hsub : (MulOpposite.op (∑ j : Fin m, c j • (y.1 j).unop) • z).1 =
        MulOpposite.op (∑ j : Fin m, c j • (y.1 j).unop) • z.1 := rfl
    rw [← hsub, hφtilde_L]
    exact hφvan _ hmem
  have hα_exists : ∀ r : I, ∃ d : OpCharDual R M, map π d = r.1 • φtilde := by
    intro r
    have hex := map_exact_of_shortExact L.subtype π hπ (fun v => by
      simp [L, LinearMap.mem_ker])
    refine (hex (r.1 • φtilde)).mp ?_
    refine ext fun z => ?_
    change φtilde.toChar (MulOpposite.op r.1 • z.1) = 0
    exact hI_van r.1 r.2 z
  let αFun : I → OpCharDual R M := fun r => Classical.choose (hα_exists r)
  have hα_spec : ∀ r : I, map π (αFun r) = r.1 • φtilde := fun r =>
    Classical.choose_spec (hα_exists r)
  have hmap_inj := map_injective_of_surjective π hπ
  let α : I →ₗ[R] OpCharDual R M :=
    { toFun := αFun
      map_add' := fun r₁ r₂ => hmap_inj (by
        rw [map_add, hα_spec, hα_spec, hα_spec]; exact add_smul r₁.1 r₂.1 φtilde)
      map_smul' := fun s r => hmap_inj (by
        rw [map_smul, hα_spec, hα_spec]; exact mul_smul s r.1 φtilde) }
  obtain ⟨β, hβ⟩ := hBaer I α
  let χ : OpCharDual R (Fin m → Rᵐᵒᵖ) := map π (β 1)
  have hχ_y : χ.toChar y.1 = 0 := by
    change (β 1).toChar (π y.1) = 0
    have hy0 : π y.1 = 0 := y.2
    rw [hy0, map_zero]
  have hχ_eq : ∀ j : Fin m,
      χ.toChar (y.1 j • Pi.single j (1 : Rᵐᵒᵖ)) = φtilde.toChar (y.1 j • Pi.single j (1 : Rᵐᵒᵖ)) := by
    intro j
    have hjI : (y.1 j).unop ∈ I := Ideal.subset_span ⟨j, rfl⟩
    have h1 : (y.1 j).unop • χ = (y.1 j).unop • φtilde := by
      calc (y.1 j).unop • χ
          = map π ((y.1 j).unop • β 1) := by rw [map_smul]
        _ = map π (β ((y.1 j).unop • 1)) := by rw [← map_smul]
        _ = map π (β (y.1 j).unop) := by rw [smul_eq_mul, mul_one]
        _ = map π (α ⟨(y.1 j).unop, hjI⟩) := by rw [hβ (y.1 j).unop hjI]
        _ = (y.1 j).unop • φtilde := hα_spec ⟨(y.1 j).unop, hjI⟩
    have h2 := congrArg (fun d : OpCharDual R (Fin m → Rᵐᵒᵖ) => d.toChar (Pi.single j (1 : Rᵐᵒᵖ))) h1
    change χ.toChar (MulOpposite.op (y.1 j).unop • Pi.single j (1 : Rᵐᵒᵖ)) =
      φtilde.toChar (MulOpposite.op (y.1 j).unop • Pi.single j (1 : Rᵐᵒᵖ)) at h2
    simpa only [MulOpposite.op_unop] using h2
  have hsum : χ.toChar y.1 = φtilde.toChar y.1 := by
    conv_lhs => rw [← eq_sum_single y.1]
    conv_rhs => rw [← eq_sum_single y.1]
    rw [map_sum, map_sum]
    exact Finset.sum_congr rfl fun j _ => hχ_eq j
  rw [hχ_y, hφtilde_L] at hsum
  exact hφy hsum.symm

private lemma projective_of_injective_opCharDual_of_finite {R : Type} [Ring R] [IsNoetherianRing Rᵐᵒᵖ]
    (M : ModuleCat.{0} Rᵐᵒᵖ) [Module.Finite Rᵐᵒᵖ M]
    (hInj : Injective (obj M)) : Projective M := by
  classical
  obtain ⟨m, f, hf⟩ := Module.Finite.exists_fin' Rᵐᵒᵖ M
  let L := LinearMap.ker f
  have hLfin : Module.Finite Rᵐᵒᵖ L := inferInstance
  obtain ⟨s, hs⟩ := hLfin.fg_top
  have hind : ∀ t : Finset L, ∃ u : (Fin m → Rᵐᵒᵖ) →ₗ[Rᵐᵒᵖ] L, ∀ x ∈ t, u x.1 = x := by
    intro t
    induction t using Finset.induction_on with
    | empty => exact ⟨0, by simp⟩
    | @insert y t _ ih =>
      obtain ⟨u', hu'⟩ := ih
      obtain ⟨v, hv⟩ := exists_retract_one_of_injective_opCharDual f hf hInj (y - u' y.1)
      refine ⟨u' + v.comp (LinearMap.id - L.subtype.comp u'), fun x hx => ?_⟩
      rcases Finset.mem_insert.mp hx with rfl | hxt
      · change u' x.1 + v (x.1 - (u' x.1).1) = x
        have hsub : x.1 - (u' x.1).1 = (x - u' x.1).1 := rfl
        rw [hsub, hv, add_sub_cancel]
      · have h1 := hu' x hxt
        change u' x.1 + v (x.1 - (u' x.1).1) = x
        rw [h1, sub_self, map_zero, add_zero]
  obtain ⟨u, hu⟩ := hind s
  have hu_all : ∀ x : L, u x.1 = x := by
    intro x
    have hx : x ∈ Submodule.span Rᵐᵒᵖ (s : Set L) := hs.symm ▸ Submodule.mem_top
    refine Submodule.span_induction (fun y hy => hu y hy) (by simp)
      (fun a b _ _ ha hb => by simp [ha, hb])
      (fun r a _ ha => by simp [ha]) hx
  let p : (Fin m → Rᵐᵒᵖ) →ₗ[Rᵐᵒᵖ] (Fin m → Rᵐᵒᵖ) := LinearMap.id - L.subtype.comp u
  have hp_ker : LinearMap.ker f ≤ LinearMap.ker p := by
    intro v hv
    rw [LinearMap.mem_ker]
    change v - (u v).1 = 0
    have h1 := hu_all ⟨v, hv⟩
    rw [h1]
    exact sub_self v
  let σ : M →ₗ[Rᵐᵒᵖ] (Fin m → Rᵐᵒᵖ) :=
    (L.liftQ p hp_ker).comp (LinearMap.quotKerEquivOfSurjective f hf).symm.toLinearMap
  have hsec : f.comp σ = LinearMap.id := by
    ext x
    obtain ⟨v, rfl⟩ := hf x
    have h1 : (LinearMap.quotKerEquivOfSurjective f hf).symm (f v) = Submodule.Quotient.mk v := by
      apply (LinearMap.quotKerEquivOfSurjective f hf).injective
      simp [LinearMap.quotKerEquivOfSurjective]
    change f (L.liftQ p hp_ker ((LinearMap.quotKerEquivOfSurjective f hf).symm (f v))) = f v
    rw [h1, Submodule.liftQ_apply]
    change f (v - (u v).1) = f v
    rw [map_sub, (u v).2, sub_zero]
  have hModProj : Module.Projective Rᵐᵒᵖ M := Module.Projective.of_split σ f hsec
  exact ModuleCat.projective_of_categoryTheory_projective M

private lemma hasProjectiveDimensionLE_of_hasInjectiveDimensionLE {R : Type} [Ring R]
    [IsNoetherianRing Rᵐᵒᵖ] (M : ModuleCat.{0} Rᵐᵒᵖ) [Module.Finite Rᵐᵒᵖ M] (n : ℕ)
    [HasInjectiveDimensionLE (obj M) n] : HasProjectiveDimensionLE M n := by
  induction n generalizing M with
  | zero =>
    have hI : Injective (obj M) := injective_iff_hasInjectiveDimensionLT_one.mpr ‹_›
    have hP : Projective M := projective_of_injective_opCharDual_of_finite M hI
    exact (projective_iff_hasProjectiveDimensionLE_zero M).mp hP
  | succ n ih =>
    obtain ⟨m, f, hf⟩ := Module.Finite.exists_fin' Rᵐᵒᵖ M
    let S := f.shortComplexKer
    have hS : S.ShortExact := LinearMap.shortExact_shortComplexKer hf
    have hKfin : Module.Finite Rᵐᵒᵖ S.X₁ := inferInstance
    have hP2 : Projective S.X₂ := ModuleCat.projective_of_categoryTheory_projective S.X₂
    have hIP2 : Injective (obj S.X₂) := injective_of_projective S.X₂
    have hSd := shortExact_dual S hS
    have hIK : HasInjectiveDimensionLE (obj S.X₁) n :=
      (hSd.hasInjectiveDimensionLT_X₃_iff n hIP2).mpr ‹_›
    have hPK : HasProjectiveDimensionLE S.X₁ n := ih S.X₁
    exact (hS.hasProjectiveDimensionLT_X₃_iff n hP2).mpr hPK

end OpCharDual

end OpCharDual

section LeftCharDual

/-- Character dual of a left `R`-module `M`, equipped with its canonical left `Rᵐᵒᵖ`-module
structure `(a • c) m = c (a.unop • m)`. -/
private structure LeftCharDual (R : Type) [Ring R] (M : Type) [AddCommGroup M] [Module R M] : Type where
  toChar : CharacterModule M

namespace LeftCharDual

variable {R : Type} [Ring R] {M N P : Type}
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [AddCommGroup P] [Module R P]

private lemma ext {c₁ c₂ : LeftCharDual R M} (h : ∀ m, c₁.toChar m = c₂.toChar m) : c₁ = c₂ := by
  cases c₁; cases c₂; congr; exact CharacterModule.ext (A := M) h

private instance : AddCommGroup (LeftCharDual R M) where
  add c₁ c₂ := ⟨c₁.toChar + c₂.toChar⟩
  zero := ⟨0⟩
  neg c := ⟨-c.toChar⟩
  nsmul n c := ⟨n • c.toChar⟩
  zsmul n c := ⟨n • c.toChar⟩
  add_assoc a b c := ext fun m => add_assoc _ _ _
  zero_add a := ext fun m => zero_add _
  add_zero a := ext fun m => add_zero _
  nsmul_zero a := ext fun m => by
    change ((0 : ℕ) • a.toChar) m = (0 : CharacterModule M) m
    rw [zero_smul]
  nsmul_succ n a := ext fun m => by
    change ((n + 1) • a.toChar) m = (n • a.toChar) m + a.toChar m
    rw [add_smul, one_smul]; rfl
  zsmul_zero' a := ext fun m => by
    change ((0 : ℤ) • a.toChar) m = (0 : CharacterModule M) m
    rw [zero_smul]
  zsmul_succ' n a := ext fun m => by
    change ((Int.ofNat n.succ) • a.toChar) m = ((Int.ofNat n) • a.toChar) m + a.toChar m
    rw [Int.ofNat_eq_natCast, Nat.cast_succ, add_smul, one_smul]; rfl
  zsmul_neg' n a := ext fun m => by
    change ((Int.negSucc n) • a.toChar) m = -(((Int.ofNat n.succ) • a.toChar) m)
    rw [Int.negSucc_eq, neg_smul, Int.ofNat_eq_natCast, Nat.cast_succ]; rfl
  neg_add_cancel a := ext fun m => neg_add_cancel _
  add_comm a b := ext fun m => add_comm _ _

private instance : Module Rᵐᵒᵖ (LeftCharDual R M) where
  smul a c :=
    ⟨{ toFun := fun m => c.toChar (a.unop • m)
       map_zero' := by simp
       map_add' := fun x y => by rw [smul_add, map_add] }⟩
  one_smul c := ext fun m => by
    change c.toChar ((1 : Rᵐᵒᵖ).unop • m) = c.toChar m
    simp
  mul_smul a b c := ext fun m => by
    change c.toChar ((a * b).unop • m) = c.toChar (b.unop • (a.unop • m))
    rw [MulOpposite.unop_mul, mul_smul]
  smul_zero _ := ext fun _ => rfl
  smul_add _ _ _ := ext fun _ => rfl
  add_smul a b c := ext fun m => by
    change c.toChar ((a + b).unop • m) = c.toChar (a.unop • m) + c.toChar (b.unop • m)
    rw [MulOpposite.unop_add, add_smul, map_add]
  zero_smul c := ext fun m => by
    change c.toChar ((0 : Rᵐᵒᵖ).unop • m) = 0
    simp

private def map (f : M →ₗ[R] N) : LeftCharDual R N →ₗ[Rᵐᵒᵖ] LeftCharDual R M where
  toFun c := ⟨c.toChar.comp f.toAddMonoidHom⟩
  map_add' _ _ := ext fun _ => rfl
  map_smul' a c := ext fun m => by
    change c.toChar (a.unop • f m) = c.toChar (f (a.unop • m))
    rw [LinearMap.map_smul]

private lemma map_comp (f : M →ₗ[R] N) (g : N →ₗ[R] P) :
    map (g.comp f) = (map f).comp (map g) := by
  apply LinearMap.ext; intro c; exact ext fun _ => rfl

private lemma map_injective_of_surjective (f : M →ₗ[R] N) (hf : Function.Surjective f) :
    Function.Injective (map f) := by
  intro c₁ c₂ h
  refine ext fun n => ?_
  obtain ⟨m, rfl⟩ := hf n
  exact congrArg (fun d : LeftCharDual R M => d.toChar m) h

private lemma map_surjective_of_injective (f : M →ₗ[R] N) (hf : Function.Injective f) :
    Function.Surjective (map f) := by
  intro c
  obtain ⟨d, hd⟩ := (Module.Baer.of_divisible (AddCircle (1 : ℚ))).extension_property_addMonoidHom
    f.toAddMonoidHom hf c.toChar
  exact ⟨⟨d⟩, ext fun m => congrArg (fun g : M →+ AddCircle (1 : ℚ) => g m) hd⟩

private lemma map_exact_of_shortExact (f : M →ₗ[R] N) (g : N →ₗ[R] P)
    (hg : Function.Surjective g) (hex : Function.Exact f g) :
    Function.Exact (map g) (map f) := by
  intro c
  constructor
  · intro hfc
    have hvan : ∀ n, g n = 0 → c.toChar n = 0 := by
      intro n hn
      obtain ⟨m, rfl⟩ := (hex n).mp hn
      exact congrArg (fun d : LeftCharDual R M => d.toChar m) hfc
    let liftFun : P → AddCircle (1 : ℚ) := fun p => c.toChar (Classical.choose (hg p))
    have hlift : ∀ n, liftFun (g n) = c.toChar n := by
      intro n
      have hspec : g (Classical.choose (hg (g n))) = g n := Classical.choose_spec (hg (g n))
      have hsub : g (Classical.choose (hg (g n)) - n) = 0 := by rw [map_sub, hspec, sub_self]
      have h0 := hvan _ hsub
      rw [map_sub, sub_eq_zero] at h0
      exact h0
    let cP : LeftCharDual R P :=
      ⟨{ toFun := liftFun
         map_zero' := by
           have := hlift 0
           rw [map_zero, map_zero] at this
           exact this
         map_add' := fun p₁ p₂ => by
           obtain ⟨n₁, rfl⟩ := hg p₁
           obtain ⟨n₂, rfl⟩ := hg p₂
           rw [← map_add, hlift, hlift, hlift, map_add] }⟩
    exact ⟨cP, ext fun n => hlift n⟩
  · rintro ⟨d, rfl⟩
    refine ext fun m => ?_
    change d.toChar (g (f m)) = 0
    have h0 : g (f m) = 0 := (hex (f m)).mpr ⟨m, rfl⟩
    rw [h0, map_zero]

private def obj (M : ModuleCat.{0} R) : ModuleCat.{0} Rᵐᵒᵖ :=
  ModuleCat.of Rᵐᵒᵖ (LeftCharDual R M)

private lemma shortExact_dual (S : ShortComplex (ModuleCat.{0} R)) (hS : S.ShortExact) :
    (ModuleCat.shortComplexOfCompEqZero (map S.g.hom) (map S.f.hom) (by
      rw [← map_comp]
      apply LinearMap.ext
      intro c
      refine ext fun m => ?_
      change c.toChar (S.g (S.f m)) = 0
      rw [S.moduleCat_zero_apply, map_zero])).ShortExact := by
  have hex : Function.Exact S.f.hom S.g.hom :=
    (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact S).mp hS.exact
  have hinj : Function.Injective S.f.hom := hS.moduleCat_injective_f
  have hsurj : Function.Surjective S.g.hom := hS.moduleCat_surjective_g
  exact ModuleCat.shortComplex_shortExact _
    (map_exact_of_shortExact S.f.hom S.g.hom hsurj hex)
    (map_injective_of_surjective S.g.hom hsurj)
    (map_surjective_of_injective S.f.hom hinj)

private lemma injective_of_projective (P : ModuleCat.{0} R) [Projective P] :
    Injective (obj P) := by
  have hP : Module.Projective R P := inferInstance
  rw [← Module.injective_iff_injective_object]
  refine ⟨fun {Q₁ Q₂} _ _ _ _ ι hι f => ?_⟩
  let fT : P →ₗ[R] OpCharDual R Q₁ :=
    { toFun := fun p =>
        ⟨{ toFun := fun q => (f q).toChar p
           map_zero' := by rw [map_zero]; rfl
           map_add' := fun x y => by rw [map_add]; rfl }⟩
      map_add' := fun p₁ p₂ => OpCharDual.ext fun q => by
        change (f q).toChar (p₁ + p₂) = (f q).toChar p₁ + (f q).toChar p₂
        rw [map_add]
      map_smul' := fun r p => OpCharDual.ext fun q => by
        change (f q).toChar (r • p) = (f (MulOpposite.op r • q)).toChar p
        rw [LinearMap.map_smul]
        change (f q).toChar (r • p) = (f q).toChar ((MulOpposite.op r).unop • p)
        simp }
  let ιDual : OpCharDual R Q₂ →ₗ[R] OpCharDual R Q₁ := OpCharDual.map ι
  have hsurj : Function.Surjective ιDual := OpCharDual.map_surjective_of_injective ι hι
  obtain ⟨gT, hgT⟩ := Module.projective_lifting_property ιDual fT hsurj
  refine ⟨{ toFun := fun q₂ =>
              ⟨{ toFun := fun p => (gT p).toChar q₂
                 map_zero' := by
                   change (gT 0).toChar q₂ = 0
                   rw [map_zero]; rfl
                 map_add' := fun p₁ p₂ => by
                   change (gT (p₁ + p₂)).toChar q₂ = (gT p₁).toChar q₂ + (gT p₂).toChar q₂
                   rw [map_add]; rfl }⟩
            map_add' := fun x y => ext fun p => map_add (gT p).toChar x y
            map_smul' := fun a q₂ => ext fun p => by
              change (gT p).toChar (a • q₂) = (gT (a.unop • p)).toChar q₂
              have h1 : gT (a.unop • p) = a.unop • gT p := map_smul gT a.unop p
              rw [h1]
              change (gT p).toChar (a • q₂) = (gT p).toChar (MulOpposite.op a.unop • q₂)
              simp }, ?_⟩
  intro q₁
  refine ext fun p => ?_
  have h1 := LinearMap.congr_fun hgT p
  exact congrArg (fun d : OpCharDual R Q₁ => d.toChar q₁) h1

private lemma hasInjectiveDimensionLE_of_hasProjectiveDimensionLE {R : Type} [Ring R]
    (M : ModuleCat.{0} R) (n : ℕ) [HasProjectiveDimensionLE M n] :
    HasInjectiveDimensionLE (obj M) n := by
  induction n generalizing M with
  | zero =>
    have hP : Projective M := (projective_iff_hasProjectiveDimensionLE_zero M).mpr ‹_›
    have hI : Injective (obj M) := injective_of_projective M
    exact injective_iff_hasInjectiveDimensionLT_one.mp hI
  | succ n ih =>
    let S := M.projectiveShortComplex
    have hS : S.ShortExact := ModuleCat.shortExact_projectiveShortComplex M
    have hP2 : Projective S.X₂ := inferInstance
    have hIP2 : Injective (obj S.X₂) := injective_of_projective S.X₂
    have hPK : HasProjectiveDimensionLE S.X₁ n :=
      (hS.hasProjectiveDimensionLT_X₃_iff n hP2).mp ‹_›
    have hIK : HasInjectiveDimensionLE (obj S.X₁) n := ih S.X₁
    have hSd := shortExact_dual S hS
    exact (hSd.hasInjectiveDimensionLT_X₃_iff n hIP2).mp hIK

private lemma exists_retract_one_of_injective_leftCharDual {R : Type} [Ring R]
    {M : Type} [AddCommGroup M] [Module R M] {m : ℕ}
    (π : (Fin m → R) →ₗ[R] M) (hπ : Function.Surjective π)
    (hInj : Injective (obj (ModuleCat.of R M)))
    (y : LinearMap.ker π) :
    ∃ u : (Fin m → R) →ₗ[R] LinearMap.ker π, u y.1 = y := by
  let L := LinearMap.ker π
  have hBaer : Module.Baer Rᵐᵒᵖ (LeftCharDual R M) :=
    Module.Baer.iff_injective.mpr ((Module.injective_iff_injective_object Rᵐᵒᵖ _).mpr hInj)
  let Φ : (Fin m → L) →+ L :=
    { toFun := fun z => ∑ j : Fin m, y.1 j • z j
      map_zero' := by simp
      map_add' := fun z₁ z₂ => by simp [smul_add, Finset.sum_add_distrib] }
  suffices hy : y ∈ Φ.range by
    obtain ⟨z, hz⟩ := hy
    refine ⟨{ toFun := fun v => ∑ j : Fin m, v j • z j
              map_add' := fun v₁ v₂ => by simp [add_smul, Finset.sum_add_distrib]
              map_smul' := fun r v => by
                simp only [Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum, RingHom.id_apply] }, hz⟩
  by_contra hnot
  let Q := L ⧸ Φ.range
  have hqne : (QuotientAddGroup.mk y : Q) ≠ 0 := by
    intro h0
    rw [QuotientAddGroup.eq_zero_iff] at h0
    exact hnot h0
  obtain ⟨ψ, hψ⟩ := CharacterModule.exists_character_apply_ne_zero_of_ne_zero hqne
  let φ : CharacterModule L := ψ.comp (QuotientAddGroup.mk' Φ.range)
  have hφy : φ y ≠ 0 := hψ
  have hφvan : ∀ w ∈ Φ.range, φ w = 0 := by
    intro w hw
    change ψ (QuotientAddGroup.mk w) = 0
    have h0 : (QuotientAddGroup.mk w : Q) = 0 := (QuotientAddGroup.eq_zero_iff w).mpr hw
    rw [h0, map_zero]
  obtain ⟨φext, hφext⟩ :=
    (Module.Baer.of_divisible (AddCircle (1 : ℚ))).extension_property_addMonoidHom
      L.subtype.toAddMonoidHom L.injective_subtype φ
  let φtilde : LeftCharDual R (Fin m → R) := ⟨φext⟩
  have hφtilde_L : ∀ z : L, φtilde.toChar z.1 = φ z := fun z =>
    congrArg (fun g : L →+ AddCircle (1 : ℚ) => g z) hφext
  let I : Ideal Rᵐᵒᵖ := Ideal.span (Set.range fun j : Fin m => MulOpposite.op (y.1 j))
  have hI_van : ∀ (a : Rᵐᵒᵖ), a ∈ I → ∀ z : L, φtilde.toChar (a.unop • z.1) = 0 := by
    intro a ha z
    rw [Submodule.mem_span_range_iff_exists_fun] at ha
    obtain ⟨c, rfl⟩ := ha
    have hmem : (∑ j : Fin m, c j • MulOpposite.op (y.1 j)).unop • z ∈ Φ.range := by
      refine ⟨fun j => (c j).unop • z, ?_⟩
      change ∑ j : Fin m, y.1 j • ((c j).unop • z) = _
      have hunop : (∑ j : Fin m, c j • MulOpposite.op (y.1 j)).unop =
          ∑ j : Fin m, (c j • MulOpposite.op (y.1 j)).unop :=
        map_sum MulOpposite.opAddEquiv.symm _ _
      rw [hunop, Finset.sum_smul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [smul_eq_mul, MulOpposite.unop_mul, MulOpposite.unop_op, mul_smul]
    have hsub : ((∑ j : Fin m, c j • MulOpposite.op (y.1 j)).unop • z).1 =
        (∑ j : Fin m, c j • MulOpposite.op (y.1 j)).unop • z.1 := rfl
    rw [← hsub, hφtilde_L]
    exact hφvan _ hmem
  have hα_exists : ∀ a : I, ∃ d : LeftCharDual R M, map π d = a.1 • φtilde := by
    intro a
    have hex := map_exact_of_shortExact L.subtype π hπ (fun v => by
      simp [L, LinearMap.mem_ker])
    refine (hex (a.1 • φtilde)).mp ?_
    refine ext fun z => ?_
    change φtilde.toChar (a.1.unop • z.1) = 0
    exact hI_van a.1 a.2 z
  let αFun : I → LeftCharDual R M := fun a => Classical.choose (hα_exists a)
  have hα_spec : ∀ a : I, map π (αFun a) = a.1 • φtilde := fun a =>
    Classical.choose_spec (hα_exists a)
  have hmap_inj := map_injective_of_surjective π hπ
  let α : I →ₗ[Rᵐᵒᵖ] LeftCharDual R M :=
    { toFun := αFun
      map_add' := fun a₁ a₂ => hmap_inj (by
        rw [map_add, hα_spec, hα_spec, hα_spec]; exact add_smul a₁.1 a₂.1 φtilde)
      map_smul' := fun s a => hmap_inj (by
        rw [map_smul, hα_spec, hα_spec]; exact mul_smul s a.1 φtilde) }
  obtain ⟨β, hβ⟩ := hBaer I α
  let χ : LeftCharDual R (Fin m → R) := map π (β 1)
  have hχ_y : χ.toChar y.1 = 0 := by
    change (β 1).toChar (π y.1) = 0
    have hy0 : π y.1 = 0 := y.2
    rw [hy0, map_zero]
  have hχ_eq : ∀ j : Fin m,
      χ.toChar (y.1 j • Pi.single j (1 : R)) = φtilde.toChar (y.1 j • Pi.single j (1 : R)) := by
    intro j
    have hjI : MulOpposite.op (y.1 j) ∈ I := Ideal.subset_span ⟨j, rfl⟩
    have h1 : MulOpposite.op (y.1 j) • χ = MulOpposite.op (y.1 j) • φtilde := by
      calc MulOpposite.op (y.1 j) • χ
          = map π (MulOpposite.op (y.1 j) • β 1) := by rw [map_smul]
        _ = map π (β (MulOpposite.op (y.1 j) • 1)) := by rw [← map_smul]
        _ = map π (β (MulOpposite.op (y.1 j))) := by rw [smul_eq_mul, mul_one]
        _ = map π (α ⟨MulOpposite.op (y.1 j), hjI⟩) := by rw [hβ (MulOpposite.op (y.1 j)) hjI]
        _ = MulOpposite.op (y.1 j) • φtilde := hα_spec ⟨MulOpposite.op (y.1 j), hjI⟩
    have h2 := congrArg (fun d : LeftCharDual R (Fin m → R) => d.toChar (Pi.single j (1 : R))) h1
    change χ.toChar ((MulOpposite.op (y.1 j)).unop • Pi.single j (1 : R)) =
      φtilde.toChar ((MulOpposite.op (y.1 j)).unop • Pi.single j (1 : R)) at h2
    simpa only [MulOpposite.unop_op] using h2
  have hsum : χ.toChar y.1 = φtilde.toChar y.1 := by
    conv_lhs => rw [← OpCharDual.eq_sum_single y.1]
    conv_rhs => rw [← OpCharDual.eq_sum_single y.1]
    rw [map_sum, map_sum]
    exact Finset.sum_congr rfl fun j _ => hχ_eq j
  rw [hχ_y, hφtilde_L] at hsum
  exact hφy hsum.symm

private lemma projective_of_injective_leftCharDual_of_finite {R : Type} [Ring R] [IsNoetherianRing R]
    (M : ModuleCat.{0} R) [Module.Finite R M]
    (hInj : Injective (obj M)) : Projective M := by
  classical
  obtain ⟨m, f, hf⟩ := Module.Finite.exists_fin' R M
  let L := LinearMap.ker f
  have hLfin : Module.Finite R L := inferInstance
  obtain ⟨s, hs⟩ := hLfin.fg_top
  have hind : ∀ t : Finset L, ∃ u : (Fin m → R) →ₗ[R] L, ∀ x ∈ t, u x.1 = x := by
    intro t
    induction t using Finset.induction_on with
    | empty => exact ⟨0, by simp⟩
    | @insert y t _ ih =>
      obtain ⟨u', hu'⟩ := ih
      obtain ⟨v, hv⟩ := exists_retract_one_of_injective_leftCharDual f hf hInj (y - u' y.1)
      refine ⟨u' + v.comp (LinearMap.id - L.subtype.comp u'), fun x hx => ?_⟩
      rcases Finset.mem_insert.mp hx with rfl | hxt
      · change u' x.1 + v (x.1 - (u' x.1).1) = x
        have hsub : x.1 - (u' x.1).1 = (x - u' x.1).1 := rfl
        rw [hsub, hv, add_sub_cancel]
      · have h1 := hu' x hxt
        change u' x.1 + v (x.1 - (u' x.1).1) = x
        rw [h1, sub_self, map_zero, add_zero]
  obtain ⟨u, hu⟩ := hind s
  have hu_all : ∀ x : L, u x.1 = x := by
    intro x
    have hx : x ∈ Submodule.span R (s : Set L) := hs.symm ▸ Submodule.mem_top
    refine Submodule.span_induction (fun y hy => hu y hy) (by simp)
      (fun a b _ _ ha hb => by simp [ha, hb])
      (fun r a _ ha => by simp [ha]) hx
  let p : (Fin m → R) →ₗ[R] (Fin m → R) := LinearMap.id - L.subtype.comp u
  have hp_ker : LinearMap.ker f ≤ LinearMap.ker p := by
    intro v hv
    rw [LinearMap.mem_ker]
    change v - (u v).1 = 0
    have h1 := hu_all ⟨v, hv⟩
    rw [h1]
    exact sub_self v
  let σ : M →ₗ[R] (Fin m → R) :=
    (L.liftQ p hp_ker).comp (LinearMap.quotKerEquivOfSurjective f hf).symm.toLinearMap
  have hsec : f.comp σ = LinearMap.id := by
    ext x
    obtain ⟨v, rfl⟩ := hf x
    have h1 : (LinearMap.quotKerEquivOfSurjective f hf).symm (f v) = Submodule.Quotient.mk v := by
      apply (LinearMap.quotKerEquivOfSurjective f hf).injective
      simp [LinearMap.quotKerEquivOfSurjective]
    change f (L.liftQ p hp_ker ((LinearMap.quotKerEquivOfSurjective f hf).symm (f v))) = f v
    rw [h1, Submodule.liftQ_apply]
    change f (v - (u v).1) = f v
    rw [map_sub, (u v).2, sub_zero]
  have hModProj : Module.Projective R M := Module.Projective.of_split σ f hsec
  exact ModuleCat.projective_of_categoryTheory_projective M

private lemma hasProjectiveDimensionLE_of_hasInjectiveDimensionLE {R : Type} [Ring R]
    [IsNoetherianRing R] (M : ModuleCat.{0} R) [Module.Finite R M] (n : ℕ)
    [HasInjectiveDimensionLE (obj M) n] : HasProjectiveDimensionLE M n := by
  induction n generalizing M with
  | zero =>
    have hI : Injective (obj M) := injective_iff_hasInjectiveDimensionLT_one.mpr ‹_›
    have hP : Projective M := projective_of_injective_leftCharDual_of_finite M hI
    exact (projective_iff_hasProjectiveDimensionLE_zero M).mp hP
  | succ n ih =>
    obtain ⟨m, f, hf⟩ := Module.Finite.exists_fin' R M
    let S := f.shortComplexKer
    have hS : S.ShortExact := LinearMap.shortExact_shortComplexKer hf
    have hKfin : Module.Finite R S.X₁ := inferInstance
    have hP2 : Projective S.X₂ := ModuleCat.projective_of_categoryTheory_projective S.X₂
    have hIP2 : Injective (obj S.X₂) := injective_of_projective S.X₂
    have hSd := shortExact_dual S hS
    have hIK : HasInjectiveDimensionLE (obj S.X₁) n :=
      (hSd.hasInjectiveDimensionLT_X₃_iff n hIP2).mpr ‹_›
    have hPK : HasProjectiveDimensionLE S.X₁ n := ih S.X₁
    exact (hS.hasProjectiveDimensionLT_X₃_iff n hP2).mpr hPK

end LeftCharDual

end LeftCharDual

section GoldieOre

private def rAnn {A : Type} [Ring A] (a : A) : Submodule Aᵐᵒᵖ Aᵐᵒᵖ where
  carrier := {s : Aᵐᵒᵖ | a * s.unop = 0}
  add_mem' := fun {s t} hs ht => by
    change a * (s + t).unop = 0
    rw [MulOpposite.unop_add, mul_add, hs, ht, add_zero]
  zero_mem' := by
    change a * (0 : Aᵐᵒᵖ).unop = 0
    rw [MulOpposite.unop_zero, mul_zero]
  smul_mem' := fun r {s} hs => by
    change a * (r • s).unop = 0
    rw [smul_eq_mul, MulOpposite.unop_mul, ← mul_assoc, hs, zero_mul]

private def lAnn {A : Type} [Ring A] (a : A) : Submodule A A where
  carrier := {r : A | r * a = 0}
  add_mem' := fun {x y} hx hy => by
    change (x + y) * a = 0
    rw [add_mul, hx, hy, add_zero]
  zero_mem' := by
    change (0 : A) * a = 0
    rw [zero_mul]
  smul_mem' := fun r {x} hx => by
    change (r • x) * a = 0
    rw [smul_eq_mul, mul_assoc, hx, mul_zero]

private lemma mul_pow_shift {A : Type} [Ring A] (a r : A) :
    ∀ k : ℕ, a * (r * a) ^ k = (a * r) ^ k * a
  | 0 => by simp
  | k + 1 => by
    rw [pow_succ, pow_succ, ← mul_assoc, mul_pow_shift a r k, mul_assoc, mul_assoc, ← mul_assoc a r a]

private lemma exists_non_nilpotent_of_semiprime {A : Type} [Ring A] [IsNoetherianRing Aᵐᵒᵖ]
    (hsp : ∀ a : A, (∀ x : A, a * x * a = 0) → a = 0)
    (I : Submodule A A) (hI : I ≠ ⊥) :
    ∃ x ∈ I, ∀ k : ℕ, x ^ (k + 1) ≠ 0 := by
  classical
  by_contra hnil
  push Not at hnil
  have hSne : ({J : Submodule Aᵐᵒᵖ Aᵐᵒᵖ | ∃ a ∈ I, a ≠ 0 ∧ J = rAnn a}).Nonempty := by
    have hex : ∃ a ∈ I, a ≠ 0 := by
      by_contra h
      push Not at h
      apply hI
      ext x
      simp only [Submodule.mem_bot]
      exact ⟨fun hx => h x hx, fun hx => hx ▸ I.zero_mem⟩
    obtain ⟨a, haI, ha0⟩ := hex
    exact ⟨rAnn a, a, haI, ha0, rfl⟩
  obtain ⟨Jmax, ⟨a, haI, ha0, rfl⟩, hmax⟩ :=
    set_has_maximal_iff_noetherian.mpr (inferInstance : IsNoetherian Aᵐᵒᵖ Aᵐᵒᵖ) _ hSne
  have hara : ∀ r : A, a * r * a = 0 := by
    intro r
    by_contra hne
    have hraI : r * a ∈ I := I.smul_mem r haI
    obtain ⟨m, hm⟩ := hnil (r * a) hraI
    have hex : ∃ k : ℕ, (a * r) ^ (k + 1) * a = 0 := by
      refine ⟨m, ?_⟩
      rw [← mul_pow_shift, hm, mul_zero]
    let k₀ := Nat.find hex
    have hk₀_spec : (a * r) ^ (k₀ + 1) * a = 0 := Nat.find_spec hex
    have hk₀_pos : k₀ ≠ 0 := by
      intro h0
      rw [h0] at hk₀_spec
      simp only [zero_add, pow_one] at hk₀_spec
      exact hne hk₀_spec
    obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hk₀_pos
    rw [hj] at hk₀_spec
    let y : A := (a * r) ^ (j + 1) * a
    have hy0 : y ≠ 0 := Nat.find_min hex (by omega : j < k₀)
    have hyI : y ∈ I := I.smul_mem ((a * r) ^ (j + 1)) haI
    have hle : rAnn a ≤ rAnn y := by
      intro s hs
      change y * s.unop = 0
      dsimp only [y]
      rw [mul_assoc, hs, mul_zero]
    have heq : rAnn a = rAnn y := by
      by_contra hneq
      exact hmax (rAnn y) ⟨y, hyI, hy0, rfl⟩ (lt_of_le_of_ne hle hneq)
    have hy_ra : MulOpposite.op (r * a) ∈ rAnn y := by
      change y * (MulOpposite.op (r * a)).unop = 0
      rw [MulOpposite.unop_op]
      dsimp only [y]
      calc (a * r) ^ (j + 1) * a * (r * a)
          = (a * r) ^ (j + 1) * (a * r) * a := by simp only [mul_assoc]
        _ = (a * r) ^ (j + 2) * a := by rw [← pow_succ]
        _ = 0 := hk₀_spec
    have ha_ra : MulOpposite.op (r * a) ∈ rAnn a := heq ▸ hy_ra
    change a * (MulOpposite.op (r * a)).unop = 0 at ha_ra
    rw [MulOpposite.unop_op, ← mul_assoc] at ha_ra
    exact hne ha_ra
  exact ha0 (hsp a hara)

private lemma exists_pow_lAnn_eq_sq {A : Type} [Ring A] [IsNoetherianRing A]
    {x : A} (hx : ∀ k : ℕ, x ^ (k + 1) ≠ 0) :
    ∃ k : ℕ, x ^ (k + 1) ≠ 0 ∧ lAnn (x ^ (k + 1) * x ^ (k + 1)) = lAnn (x ^ (k + 1)) := by
  let f : ℕ →o Submodule A A :=
    ⟨fun i => lAnn (x ^ (i + 1)), fun i j hij r hr => by
      change r * x ^ (j + 1) = 0
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
      have hpow : x ^ (i + d + 1) = x ^ (i + 1) * x ^ d := by
        rw [← pow_add]; congr 1; omega
      rw [hpow, ← mul_assoc, hr, zero_mul]⟩
  obtain ⟨k, hk⟩ := monotone_stabilizes_iff_noetherian.mpr (inferInstance : IsNoetherian A A) f
  refine ⟨k, hx k, ?_⟩
  have heq : f k = f (2 * k + 1) := hk (2 * k + 1) (by omega)
  have hpow : x ^ (k + 1) * x ^ (k + 1) = x ^ (2 * k + 1 + 1) := by
    rw [← pow_add]; congr 1; omega
  rw [hpow]
  exact heq.symm

private def GoodChain {A : Type} [Ring A] (E : Submodule A A) (l : List A) : Prop :=
  (∀ a ∈ l, a ∈ E ∧ a ≠ 0 ∧ lAnn (a * a) = lAnn a) ∧ l.Pairwise (fun a b => b * a = 0)

private lemma goodChain_direct {A : Type} [Ring A] {E : Submodule A A} :
    ∀ (l : List A), GoodChain E l → ∀ (f : Fin l.length → A),
      (∑ i : Fin l.length, f i * l[i]) = 0 → ∀ i : Fin l.length, f i * l[i] = 0
  | [], _, _, _, i => Fin.elim0 i
  | a :: t, hgood, f, hsum, i => by
    have ha_props := hgood.1 a (List.mem_cons_self ..)
    have hpair := List.pairwise_cons.mp hgood.2
    have ht_good : GoodChain E t := ⟨fun b hb => hgood.1 b (List.mem_cons_of_mem a hb), hpair.2⟩
    have hsplit : f 0 * a + ∑ j : Fin t.length, f j.succ * t[j] = 0 := by
      simpa [Fin.sum_univ_succ] using hsum
    have hmul_a : (∑ j : Fin t.length, f j.succ * t[j]) * a = 0 := by
      rw [Finset.sum_mul]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [mul_assoc, hpair.1 t[j] (List.getElem_mem j.isLt), mul_zero]
    have hfa2 : f 0 * (a * a) = 0 := by
      have h0 := congrArg (· * a) hsplit
      rw [add_mul, hmul_a, add_zero, zero_mul, mul_assoc] at h0
      exact h0
    have hfa0 : f 0 * a = 0 := by
      have hmem : f 0 ∈ lAnn (a * a) := hfa2
      rw [ha_props.2.2] at hmem
      exact hmem
    have htsum : (∑ j : Fin t.length, f j.succ * t[j]) = 0 := by
      rw [hfa0, zero_add] at hsplit
      exact hsplit
    refine Fin.cases hfa0 (fun j => ?_) i
    exact goodChain_direct t ht_good (fun j => f j.succ) htsum j

private lemma mem_span_list_iff {A : Type} [Ring A] (l : List A) (x : A) :
    x ∈ Submodule.span A ({a : A | a ∈ l}) →
    ∃ f : Fin l.length → A, ∑ i : Fin l.length, f i * l[i] = x := by
  intro hx
  have hset : ({a : A | a ∈ l} : Set A) = Set.range (fun i : Fin l.length => l[i]) := by
    ext a
    simp only [Set.mem_setOf_eq, Set.mem_range]
    constructor
    · intro ha
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ha
      exact ⟨⟨i, hi⟩, rfl⟩
    · rintro ⟨i, rfl⟩
      exact List.getElem_mem i.isLt
  rw [hset, Submodule.mem_span_range_iff_exists_fun] at hx
  obtain ⟨f, hf⟩ := hx
  exact ⟨f, by simpa [smul_eq_mul] using hf⟩

private lemma exists_right_regular_of_essential {A : Type} [Ring A]
    [IsNoetherianRing A] [IsNoetherianRing Aᵐᵒᵖ]
    (hsp : ∀ a : A, (∀ x : A, a * x * a = 0) → a = 0)
    (E : Submodule A A) (hE : ∀ L : Submodule A A, L ≠ ⊥ → E ⊓ L ≠ ⊥) :
    ∃ c ∈ E, ∀ r : A, r * c = 0 → r = 0 := by
  let S : Set (Submodule A A) :=
    {I : Submodule A A | ∃ l : List A, GoodChain E l ∧ I = Submodule.span A {a : A | a ∈ l}}
  have hSne : S.Nonempty := ⟨⊥, [], ⟨by simp, List.Pairwise.nil⟩, by simp⟩
  obtain ⟨Imax, ⟨l, hl, rfl⟩, hmax⟩ :=
    set_has_maximal_iff_noetherian.mpr (inferInstance : IsNoetherian A A) S hSne
  let L : Submodule A A := ⨅ (i : Fin l.length), lAnn l[i]
  have hLbot : L = ⊥ := by
    by_contra hLne
    have hELne : E ⊓ L ≠ ⊥ := hE L hLne
    obtain ⟨x, hxEL, hxnil⟩ := exists_non_nilpotent_of_semiprime hsp (E ⊓ L) hELne
    obtain ⟨k, hb0, hbAnn⟩ := exists_pow_lAnn_eq_sq hxnil
    let b : A := x ^ (k + 1)
    have hbEL : b ∈ E ⊓ L := by
      have hpow : b = x ^ k * x := pow_succ x k
      rw [hpow]
      exact (E ⊓ L).smul_mem (x ^ k) hxEL
    have hbE : b ∈ E := hbEL.1
    have hbL : b ∈ L := hbEL.2
    have hba : ∀ a ∈ l, b * a = 0 := by
      intro a ha
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ha
      exact (iInf_le (fun j : Fin l.length => lAnn l[j]) ⟨i, hi⟩) hbL
    have hl'_good : GoodChain E (l ++ [b]) := by
      refine ⟨fun a ha => ?_, ?_⟩
      · rcases List.mem_append.mp ha with hal | hab
        · exact hl.1 a hal
        · rw [List.mem_singleton.mp hab]
          exact ⟨hbE, hb0, hbAnn⟩
      · rw [List.pairwise_append]
        refine ⟨hl.2, List.pairwise_singleton _ _, fun a ha b' hb' => ?_⟩
        rw [List.mem_singleton.mp hb']
        exact hba a ha
    have hle : Submodule.span A {a : A | a ∈ l} ≤ Submodule.span A {a : A | a ∈ l ++ [b]} :=
      Submodule.span_mono fun a ha => List.mem_append_left [b] ha
    have hne : Submodule.span A {a : A | a ∈ l} ≠ Submodule.span A {a : A | a ∈ l ++ [b]} := by
      intro heq
      have hb_in : b ∈ Submodule.span A {a : A | a ∈ l} := by
        rw [heq]
        exact Submodule.subset_span (List.mem_append_right l (List.mem_singleton_self b))
      obtain ⟨f, hf⟩ := mem_span_list_iff l b hb_in
      let g : Fin (l ++ [b]).length → A := fun i =>
        if h : i.1 < l.length then f ⟨i.1, h⟩ else -1
      have hlen : (l ++ [b]).length = l.length + 1 := by simp
      have hg_sum : ∑ i : Fin (l ++ [b]).length, g i * (l ++ [b])[i] = 0 := by
        let e : Fin (l.length + 1) ≃ Fin (l ++ [b]).length := finCongr hlen.symm
        rw [← Equiv.sum_comp e, Fin.sum_univ_castSucc]
        have h1 : ∑ i : Fin l.length, g (e i.castSucc) * (l ++ [b])[e i.castSucc] =
            ∑ i : Fin l.length, f i * l[i] := by
          refine Finset.sum_congr rfl fun i _ => ?_
          have hget : (l ++ [b])[e i.castSucc] = l[i] := by
            simp only [e, finCongr_apply]
            exact List.getElem_append_left i.isLt
          have hgval : g (e i.castSucc) = f i := by simp [g, e, i.isLt]
          exact congrArg₂ (· * ·) hgval hget
        have h2 : g (e (Fin.last l.length)) * (l ++ [b])[e (Fin.last l.length)] = -b := by
          have hnlt : ¬ (e (Fin.last l.length)).1 < l.length := by simp [e]
          have hget : (l ++ [b])[e (Fin.last l.length)] = b := by simp [e]
          have hgval : g (e (Fin.last l.length)) = -1 := by simp [g, hnlt]
          rw [hget, hgval, neg_one_mul]
        rw [h1, h2, hf, add_neg_cancel]
      let ilast : Fin (l ++ [b]).length := ⟨l.length, by simp⟩
      have hlast0 := goodChain_direct (l ++ [b]) hl'_good g hg_sum ilast
      have hget_last : (l ++ [b])[ilast] = b := by simp [ilast]
      have hg_last : g ilast = -1 := by simp [g, ilast]
      rw [hget_last, hg_last, neg_one_mul, neg_eq_zero] at hlast0
      exact hb0 hlast0
    exact hmax _ ⟨l ++ [b], hl'_good, rfl⟩ (lt_of_le_of_ne hle hne)
  let c : A := ∑ i : Fin l.length, l[i]
  refine ⟨c, ?_, ?_⟩
  · exact E.sum_mem fun i _ => (hl.1 l[i] (List.getElem_mem i.isLt)).1
  · intro r hrc
    have hsum : ∑ i : Fin l.length, r * l[i] = 0 := by
      simpa only [c, Finset.mul_sum] using hrc
    have hall : ∀ i : Fin l.length, r * l[i] = 0 :=
      goodChain_direct l hl (fun _ => r) hsum
    have hrL : r ∈ L :=
      (Submodule.span_singleton_le_iff_mem r L).mp
        (le_iInf fun i => (Submodule.span_singleton_le_iff_mem r (lAnn l[i])).mpr (hall i))
    rw [hLbot] at hrL
    exact hrL

private lemma exists_essential_disjoint {A : Type} [Ring A] [IsNoetherianRing A]
    (I : Submodule A A) :
    ∃ K : Submodule A A, I ⊓ K = ⊥ ∧ ∀ L : Submodule A A, L ≠ ⊥ → (I ⊔ K) ⊓ L ≠ ⊥ := by
  let S : Set (Submodule A A) := {K : Submodule A A | I ⊓ K = ⊥}
  have hSne : S.Nonempty := ⟨⊥, inf_bot_eq I⟩
  obtain ⟨K, hK, hmax⟩ :=
    set_has_maximal_iff_noetherian.mpr (inferInstance : IsNoetherian A A) S hSne
  refine ⟨K, hK, fun L hL hdisj => ?_⟩
  have hIKL : I ⊓ (K ⊔ L) = ⊥ := by
    rw [eq_bot_iff]
    intro x ⟨hxI, hxKL⟩
    obtain ⟨k, hk, l, hl, rfl⟩ := Submodule.mem_sup.mp hxKL
    have hl_in : l ∈ (I ⊔ K) ⊓ L := by
      refine ⟨?_, hl⟩
      have : l = (k + l) - k := by abel
      rw [this]
      exact (I ⊔ K).sub_mem (Submodule.mem_sup_left hxI) (Submodule.mem_sup_right hk)
    rw [hdisj] at hl_in
    have hl0 : l = 0 := hl_in
    rw [hl0, add_zero] at hxI ⊢
    have hk_in : k ∈ I ⊓ K := ⟨hxI, hk⟩
    rw [hK] at hk_in
    exact hk_in
  have hKlt : K < K ⊔ L := by
    refine lt_of_le_of_ne le_sup_left ?_
    intro heq
    have hLleK : L ≤ K := by rw [heq]; exact le_sup_right
    have hLbot : L ≤ ⊥ := by
      rw [← hdisj]
      exact le_inf (le_trans hLleK le_sup_right) le_rfl
    exact hL (le_bot_iff.mp hLbot)
  exact hmax (K ⊔ L) hIKL hKlt

private lemma isEssential_inf {A : Type} [Ring A] {E₁ E₂ : Submodule A A}
    (h₁ : ∀ L : Submodule A A, L ≠ ⊥ → E₁ ⊓ L ≠ ⊥)
    (h₂ : ∀ L : Submodule A A, L ≠ ⊥ → E₂ ⊓ L ≠ ⊥) :
    ∀ L : Submodule A A, L ≠ ⊥ → (E₁ ⊓ E₂) ⊓ L ≠ ⊥ := by
  intro L hL
  have h1 : E₁ ⊓ L ≠ ⊥ := h₁ L hL
  have h2 : E₂ ⊓ (E₁ ⊓ L) ≠ ⊥ := h₂ (E₁ ⊓ L) h1
  rwa [← inf_assoc, inf_comm E₂ E₁] at h2

private lemma isEssential_comap_mulRight {A : Type} [Ring A] {E : Submodule A A}
    (hE : ∀ L : Submodule A A, L ≠ ⊥ → E ⊓ L ≠ ⊥) (a : A) :
    ∀ L : Submodule A A, L ≠ ⊥ →
      Submodule.comap (LinearMap.mulRight A a) E ⊓ L ≠ ⊥ := by
  intro L hL
  let La : Submodule A A := Submodule.map (LinearMap.mulRight A a) L
  by_cases hLa : La = ⊥
  · have hle : L ≤ Submodule.comap (LinearMap.mulRight A a) E := by
      intro x hx
      have h0 : x * a ∈ La := ⟨x, hx, rfl⟩
      rw [hLa, Submodule.mem_bot] at h0
      change x * a ∈ E
      rw [h0]
      exact E.zero_mem
    rw [inf_eq_right.mpr hle]
    exact hL
  · have hne : E ⊓ La ≠ ⊥ := hE La hLa
    rw [Submodule.ne_bot_iff] at hne
    obtain ⟨y, ⟨hyE, ⟨x, hxL, rfl⟩⟩, hy0⟩ := hne
    rw [Submodule.ne_bot_iff]
    refine ⟨x, ⟨hyE, hxL⟩, ?_⟩
    intro hx0
    apply hy0
    change x * a = 0
    rw [hx0, zero_mul]

private lemma left_singular_eq_zero {A : Type} [Ring A]
    [IsNoetherianRing A] [IsNoetherianRing Aᵐᵒᵖ]
    (hsp : ∀ a : A, (∀ x : A, a * x * a = 0) → a = 0) :
    ∀ a : A, (∀ L : Submodule A A, L ≠ ⊥ → lAnn a ⊓ L ≠ ⊥) → a = 0 := by
  let Z : Submodule A A :=
    { carrier := {a : A | ∀ L : Submodule A A, L ≠ ⊥ → lAnn a ⊓ L ≠ ⊥}
      add_mem' := fun {a b} ha hb L hL => by
        have hinf := isEssential_inf ha hb L hL
        intro hbot
        apply hinf
        rw [eq_bot_iff, ← hbot]
        refine inf_le_inf_right L fun x ⟨hxa, hxb⟩ => ?_
        change x * (a + b) = 0
        rw [mul_add, hxa, hxb, add_zero]
      zero_mem' := fun L hL => by
        have htop : lAnn (0 : A) = ⊤ := by
          ext x; simp [lAnn]
        rw [htop, top_inf_eq]
        exact hL
      smul_mem' := fun r {a} ha L hL => by
        have hcom := isEssential_comap_mulRight ha r L hL
        intro hbot
        apply hcom
        rw [eq_bot_iff, ← hbot]
        refine inf_le_inf_right L fun x hx => ?_
        change x * (r * a) = 0
        rw [← mul_assoc]
        exact hx }
  suffices hZ : Z = ⊥ by
    intro a ha
    have : a ∈ Z := ha
    rw [hZ, Submodule.mem_bot] at this
    exact this
  by_contra hZne
  obtain ⟨x, hxZ, hxnil⟩ := exists_non_nilpotent_of_semiprime hsp Z hZne
  obtain ⟨k, hb0, hbAnn⟩ := exists_pow_lAnn_eq_sq hxnil
  let b : A := x ^ (k + 1)
  have hbZ : b ∈ Z := by
    have hpow : b = x ^ k * x := pow_succ x k
    rw [hpow]
    exact Z.smul_mem (x ^ k) hxZ
  have hRb : Submodule.span A ({b} : Set A) ≠ ⊥ := by
    rw [Submodule.ne_bot_iff]
    exact ⟨b, Submodule.subset_span rfl, hb0⟩
  have hne := hbZ (Submodule.span A ({b} : Set A)) hRb
  rw [Submodule.ne_bot_iff] at hne
  obtain ⟨y, ⟨hyAnn, hySpan⟩, hy0⟩ := hne
  rw [SetLike.mem_coe, Submodule.mem_span_singleton] at hySpan
  obtain ⟨u, rfl⟩ := hySpan
  have hub2 : u * (b * b) = 0 := by
    rw [← mul_assoc]
    exact hyAnn
  have huAnn : u ∈ lAnn (b * b) := hub2
  rw [hbAnn] at huAnn
  exact hy0 huAnn

private lemma right_regular_span_essential {A : Type} [Ring A] [IsNoetherianRing A]
    {c : A} (hc : ∀ x : A, x * c = 0 → x = 0) :
    ∀ L : Submodule A A, L ≠ ⊥ → Submodule.span A ({c} : Set A) ⊓ L ≠ ⊥ := by
  intro L hL hdisj
  let S : ℕ →o Submodule A A :=
    ⟨fun k => ⨆ i : Fin (k + 1), Submodule.map (LinearMap.mulRight A (c ^ i.1)) L,
     fun k₁ k₂ hk => iSup_le fun i =>
       le_iSup_of_le ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.succ_le_succ hk)⟩ le_rfl⟩
  obtain ⟨k, hk⟩ := monotone_stabilizes_iff_noetherian.mpr (inferInstance : IsNoetherian A A) S
  have heq : S (k + 1) = S k := (hk (k + 1) (Nat.le_succ k)).symm
  have hstep : ∀ (m : ℕ) (f : Fin (m + 1) → A), (∀ i, f i ∈ L) →
      (∑ i : Fin (m + 1), f i * c ^ i.1) = 0 → ∀ i, f i = 0 := by
    intro m
    induction m with
    | zero =>
      intro f _ hsum i
      fin_cases i
      simpa using hsum
    | succ m ih =>
      intro f hf hsum
      have hsplit : f 0 + (∑ j : Fin (m + 1), f j.succ * c ^ j.1) * c = 0 := by
        rw [Fin.sum_univ_succ] at hsum
        simpa [pow_succ, mul_assoc, Finset.sum_mul] using hsum
      have hf0_in : f 0 ∈ Submodule.span A ({c} : Set A) ⊓ L := by
        refine ⟨?_, hf 0⟩
        have h1 : f 0 = -(∑ j : Fin (m + 1), f j.succ * c ^ j.1) * c := by
          rw [neg_mul]
          exact eq_neg_of_add_eq_zero_left hsplit
        rw [h1]
        exact Submodule.mem_span_singleton.mpr ⟨-(∑ j : Fin (m + 1), f j.succ * c ^ j.1), rfl⟩
      rw [hdisj, Submodule.mem_bot] at hf0_in
      rw [hf0_in, zero_add] at hsplit
      have hrest0 : ∑ j : Fin (m + 1), f j.succ * c ^ j.1 = 0 := hc _ hsplit
      have hrest := ih (fun j => f j.succ) (fun j => hf j.succ) hrest0
      intro i
      refine Fin.cases hf0_in (fun j => hrest j) i
  rw [Submodule.ne_bot_iff] at hL
  obtain ⟨x, hxL, hx0⟩ := hL
  have hmem : x * c ^ (k + 1) ∈ S k := by
    rw [← heq]
    refine Submodule.mem_iSup_of_mem ⟨k + 1, Nat.lt_succ_self (k + 1)⟩ ?_
    exact ⟨x, hxL, rfl⟩
  have hrep : ∀ (m : ℕ) (y : A),
      y ∈ (⨆ i : Fin (m + 1), Submodule.map (LinearMap.mulRight A (c ^ i.1)) L) →
      ∃ g : Fin (m + 1) → A, (∀ i, g i ∈ L) ∧ ∑ i : Fin (m + 1), g i * c ^ i.1 = y := by
    intro m
    induction m with
    | zero =>
      intro y hy
      have h0 : (⨆ i : Fin (0 + 1), Submodule.map (LinearMap.mulRight A (c ^ i.1)) L) =
          Submodule.map (LinearMap.mulRight A (c ^ 0)) L := by
        apply le_antisymm
        · exact iSup_le fun i => by fin_cases i; exact le_rfl
        · exact le_iSup_of_le (0 : Fin 1) le_rfl
      rw [h0] at hy
      obtain ⟨a, haL, rfl⟩ := hy
      exact ⟨fun _ => a, fun _ => haL, by simp⟩
    | succ m ih =>
      intro y hy
      have hsup : (⨆ i : Fin (m + 2), Submodule.map (LinearMap.mulRight A (c ^ i.1)) L) =
          (⨆ i : Fin (m + 1), Submodule.map (LinearMap.mulRight A (c ^ i.1)) L) ⊔
            Submodule.map (LinearMap.mulRight A (c ^ (m + 1))) L := by
        apply le_antisymm
        · refine iSup_le fun i => ?_
          refine Fin.lastCases ?_ (fun j => ?_) i
          · exact le_sup_right
          · exact le_trans (le_iSup (fun j : Fin (m + 1) =>
              Submodule.map (LinearMap.mulRight A (c ^ j.1)) L) j) le_sup_left
        · refine sup_le (iSup_le fun j => le_iSup_of_le j.castSucc le_rfl)
            (le_iSup_of_le (Fin.last (m + 1)) le_rfl)
      rw [hsup, Submodule.mem_sup] at hy
      obtain ⟨y₁, hy₁, y₂, ⟨a, haL, rfl⟩, rfl⟩ := hy
      obtain ⟨g, hgL, hgy₁⟩ := ih y₁ hy₁
      refine ⟨Fin.snoc g a, fun i => ?_, ?_⟩
      · refine Fin.lastCases ?_ (fun j => ?_) i
        · simpa using haL
        · simpa using hgL j
      · rw [Fin.sum_univ_castSucc]
        simp only [Fin.snoc_castSucc, Fin.snoc_last, Fin.val_castSucc, Fin.val_last]
        rw [hgy₁]
        rfl
  obtain ⟨g, hgL, hgx⟩ := hrep k (x * c ^ (k + 1)) hmem
  let f : Fin (k + 2) → A := Fin.snoc g (-x)
  have hfL : ∀ i : Fin (k + 2), f i ∈ L := fun i =>
    Fin.lastCases (by simpa [f] using L.neg_mem hxL) (fun j => by simpa [f] using hgL j) i
  have hfsum : ∑ i : Fin (k + 2), f i * c ^ i.1 = 0 := by
    rw [Fin.sum_univ_castSucc]
    simp only [f, Fin.snoc_castSucc, Fin.snoc_last, Fin.val_castSucc, Fin.val_last, neg_mul]
    rw [hgx, add_neg_cancel]
  have hlast := hstep (k + 1) f hfL hfsum (Fin.last (k + 1))
  simp only [f, Fin.snoc_last, neg_eq_zero] at hlast
  exact hx0 hlast

private lemma left_regular_of_right_regular {A : Type} [Ring A]
    [IsNoetherianRing A] [IsNoetherianRing Aᵐᵒᵖ]
    (hsp : ∀ a : A, (∀ x : A, a * x * a = 0) → a = 0)
    {c : A} (hc : ∀ x : A, x * c = 0 → x = 0) :
    ∀ x : A, c * x = 0 → x = 0 := by
  intro x hcx
  refine left_singular_eq_zero hsp x fun L hL => ?_
  have hess := right_regular_span_essential hc L hL
  intro hbot
  apply hess
  rw [eq_bot_iff, ← hbot]
  refine inf_le_inf_right L ?_
  rw [Submodule.span_singleton_le_iff_mem]
  change c * x = 0
  exact hcx

private lemma semiprime_op {A : Type} [Ring A]
    (hsp : ∀ a : A, (∀ x : A, a * x * a = 0) → a = 0) :
    ∀ a : Aᵐᵒᵖ, (∀ x : Aᵐᵒᵖ, a * x * a = 0) → a = 0 := by
  intro a ha
  apply MulOpposite.unop_injective
  rw [MulOpposite.unop_zero]
  refine hsp a.unop fun x => ?_
  have h := congrArg MulOpposite.unop (ha (MulOpposite.op x))
  simpa [mul_assoc] using h

private lemma isNoetherianRing_op_op {A : Type} [Ring A] [IsNoetherianRing A] :
    IsNoetherianRing Aᵐᵒᵖᵐᵒᵖ := by
  let σ : A →+* Aᵐᵒᵖᵐᵒᵖ :=
    { toFun := fun a => MulOpposite.op (MulOpposite.op a)
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hsurj : Function.Surjective σ := fun y => ⟨y.unop.unop, rfl⟩
  haveI : RingHomSurjective σ := ⟨hsurj⟩
  let f : A →ₛₗ[σ] Aᵐᵒᵖᵐᵒᵖ :=
    { toFun := σ
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact isNoetherian_of_surjective f (LinearMap.range_eq_top.mpr hsurj)

private lemma right_regular_of_left_regular {A : Type} [Ring A]
    [IsNoetherianRing A] [IsNoetherianRing Aᵐᵒᵖ]
    (hsp : ∀ a : A, (∀ x : A, a * x * a = 0) → a = 0)
    {c : A} (hc : ∀ x : A, c * x = 0 → x = 0) :
    ∀ x : A, x * c = 0 → x = 0 := by
  haveI : IsNoetherianRing Aᵐᵒᵖᵐᵒᵖ := isNoetherianRing_op_op
  have hc_op : ∀ x : Aᵐᵒᵖ, x * MulOpposite.op c = 0 → x = 0 := by
    intro x hx
    apply MulOpposite.unop_injective
    have h := congrArg MulOpposite.unop hx
    simpa using hc x.unop (by simpa using h)
  have hleft_op := left_regular_of_right_regular (semiprime_op hsp) hc_op
  intro x hxc
  have h := hleft_op (MulOpposite.op x) (by
    apply MulOpposite.unop_injective
    simpa using hxc)
  exact congrArg MulOpposite.unop h

private lemma right_ore_of_semiprime {A : Type} [Ring A]
    [IsNoetherianRing A] [IsNoetherianRing Aᵐᵒᵖ]
    (hsp : ∀ a : A, (∀ x : A, a * x * a = 0) → a = 0)
    (y s : A) (hs : ∀ x : A, x * s = 0 → x = 0) :
    ∃ (u c : A), (∀ x : A, x * c = 0 → x = 0) ∧ y * c = s * u := by
  haveI : IsNoetherianRing Aᵐᵒᵖᵐᵒᵖ := isNoetherianRing_op_op
  have hs_left : ∀ x : A, s * x = 0 → x = 0 := left_regular_of_right_regular hsp hs
  have hs_op : ∀ x : Aᵐᵒᵖ, x * MulOpposite.op s = 0 → x = 0 := by
    intro x hx
    apply MulOpposite.unop_injective
    exact hs_left x.unop (by simpa using congrArg MulOpposite.unop hx)
  have hess_s : ∀ L : Submodule Aᵐᵒᵖ Aᵐᵒᵖ, L ≠ ⊥ →
      Submodule.span Aᵐᵒᵖ ({MulOpposite.op s} : Set Aᵐᵒᵖ) ⊓ L ≠ ⊥ :=
    right_regular_span_essential hs_op
  let E : Submodule Aᵐᵒᵖ Aᵐᵒᵖ :=
    Submodule.comap (LinearMap.mulRight Aᵐᵒᵖ (MulOpposite.op y))
      (Submodule.span Aᵐᵒᵖ ({MulOpposite.op s} : Set Aᵐᵒᵖ))
  have hess_E : ∀ L : Submodule Aᵐᵒᵖ Aᵐᵒᵖ, L ≠ ⊥ → E ⊓ L ≠ ⊥ :=
    isEssential_comap_mulRight hess_s (MulOpposite.op y)
  obtain ⟨c_op, hcE, hc_op_reg⟩ := exists_right_regular_of_essential (semiprime_op hsp) E hess_E
  have hmem : c_op * MulOpposite.op y ∈ Submodule.span Aᵐᵒᵖ ({MulOpposite.op s} : Set Aᵐᵒᵖ) := hcE
  rw [Submodule.mem_span_singleton] at hmem
  obtain ⟨u_op, hu_eq⟩ := hmem
  have hmul : y * c_op.unop = s * u_op.unop := by
    have h := congrArg MulOpposite.unop hu_eq
    simpa [smul_eq_mul] using h.symm
  have hc_left : ∀ x : A, c_op.unop * x = 0 → x = 0 := by
    intro x hx
    have h := hc_op_reg (MulOpposite.op x) (by
      apply MulOpposite.unop_injective
      simpa using hx)
    exact congrArg MulOpposite.unop h
  exact ⟨u_op.unop, c_op.unop, right_regular_of_left_regular hsp hc_left, hmul⟩

private lemma regular_pow {A : Type} [Ring A] {s : A}
    (hs : ∀ x : A, x * s = 0 → x = 0) :
    ∀ (k : ℕ) (x : A), x * s ^ k = 0 → x = 0
  | 0, x, h => by simpa using h
  | k + 1, x, h => by
    rw [pow_succ, ← mul_assoc] at h
    exact regular_pow hs k x (hs (x * s ^ k) h)

/-- Core contradiction in Rainwater's proof: over a prime left and right Noetherian ring `A` that
is not semisimple, no nonzero finitely generated right `A`-module `T` admits bijective right
multiplication by every right-regular element `c : A`. -/
private lemma no_nonzero_fg_divisible_right_module {A : Type} [Ring A]
    [IsNoetherianRing A] [IsNoetherianRing Aᵐᵒᵖ]
    (hprime : ∀ a b : A, (∀ x : A, a * x * b = 0) → a = 0 ∨ b = 0)
    (hnotss : ¬ IsSemisimpleModule A A)
    {T : Type} [AddCommGroup T] [Module Aᵐᵒᵖ T] [Module.Finite Aᵐᵒᵖ T] [Nontrivial T]
    (hdiv : ∀ c : A, (∀ x : A, x * c = 0 → x = 0) →
      Function.Bijective (fun t : T => MulOpposite.op c • t)) : False := by
  haveI : IsNoetherianRing Aᵐᵒᵖᵐᵒᵖ := isNoetherianRing_op_op
  have hsp : ∀ a : A, (∀ x : A, a * x * a = 0) → a = 0 := fun a ha =>
    (hprime a a ha).elim id id
  have hsp_op := semiprime_op hsp
  -- Step 1: pick a nonzero element t₀ ∈ T and embed a nonzero right ideal J₀ into T.
  obtain ⟨t₀, ht₀⟩ := exists_ne (0 : T)
  let I₀ : Submodule Aᵐᵒᵖ Aᵐᵒᵖ :=
    { carrier := {r : Aᵐᵒᵖ | r • t₀ = 0}
      add_mem' := fun {a b} ha hb => by change (a + b) • t₀ = 0; rw [add_smul, ha, hb, add_zero]
      zero_mem' := by change (0 : Aᵐᵒᵖ) • t₀ = 0; rw [zero_smul]
      smul_mem' := fun a {b} hb => by
        change (a * b) • t₀ = 0
        rw [mul_smul, hb, smul_zero] }
  have hI₀_not_ess : ¬ ∀ L : Submodule Aᵐᵒᵖ Aᵐᵒᵖ, L ≠ ⊥ → I₀ ⊓ L ≠ ⊥ := by
    intro hess
    obtain ⟨c_op, hcI₀, hc_op_reg⟩ := exists_right_regular_of_essential hsp_op I₀ hess
    have hc_left : ∀ x : A, c_op.unop * x = 0 → x = 0 := fun x hx =>
      congrArg MulOpposite.unop (hc_op_reg (MulOpposite.op x) (by
        apply MulOpposite.unop_injective; simpa using hx))
    have hc_reg : ∀ x : A, x * c_op.unop = 0 → x = 0 := right_regular_of_left_regular hsp hc_left
    have h0 : MulOpposite.op c_op.unop • t₀ = MulOpposite.op c_op.unop • (0 : T) := by
      rw [MulOpposite.op_unop, smul_zero]; exact hcI₀
    exact ht₀ ((hdiv c_op.unop hc_reg).1 h0)
  push Not at hI₀_not_ess
  obtain ⟨J₀, hJ₀_ne, hJ₀_disj⟩ := hI₀_not_ess
  let φ₀ : J₀ →ₗ[Aᵐᵒᵖ] T :=
    { toFun := fun j => j.1 • t₀
      map_add' := fun a b => add_smul a.1 b.1 t₀
      map_smul' := fun r a => by
        change (r * a.1) • t₀ = r • (a.1 • t₀)
        rw [mul_smul] }
  have hφ₀_inj : Function.Injective φ₀ := by
    intro a b hab
    apply Subtype.ext
    have hmem : a.1 - b.1 ∈ I₀ ⊓ J₀ := by
      refine ⟨?_, J₀.sub_mem a.2 b.2⟩
      change (a.1 - b.1) • t₀ = 0
      rw [sub_smul, sub_eq_zero]
      exact hab
    rw [hJ₀_disj, Submodule.mem_bot] at hmem
    exact sub_eq_zero.mp hmem
  -- Step 2: every nonzero right ideal L of A contains a nonzero right ideal embedding into T.
  have hsub_embed : ∀ L : Submodule Aᵐᵒᵖ Aᵐᵒᵖ, L ≠ ⊥ →
      ∃ L₁ : Submodule Aᵐᵒᵖ Aᵐᵒᵖ, L₁ ≤ L ∧ L₁ ≠ ⊥ ∧ ∃ f : L₁ →ₗ[Aᵐᵒᵖ] T, Function.Injective f := by
    intro L hL
    rw [Submodule.ne_bot_iff] at hJ₀_ne hL
    obtain ⟨j_op, hj_mem, hj_ne⟩ := hJ₀_ne
    obtain ⟨l_op, hl_mem, hl_ne⟩ := hL
    have hj_u : j_op.unop ≠ 0 := fun h => hj_ne (MulOpposite.unop_injective (by simpa using h))
    have hl_u : l_op.unop ≠ 0 := fun h => hl_ne (MulOpposite.unop_injective (by simpa using h))
    have hex_b : ∃ b : A, j_op.unop * b * l_op.unop ≠ 0 := by
      by_contra h
      push Not at h
      rcases hprime j_op.unop l_op.unop h with h1 | h2
      · exact hj_u h1
      · exact hl_u h2
    obtain ⟨b, hb⟩ := hex_b
    -- Map L → J₀ given by x ↦ x * op (j_op.unop * b) = op (j_op.unop * b * x.unop)
    let ψ : L →ₗ[Aᵐᵒᵖ] J₀ :=
      { toFun := fun x =>
          ⟨x.1 * MulOpposite.op (j_op.unop * b), by
            have h1 : x.1 * MulOpposite.op (j_op.unop * b) =
                (x.1 * MulOpposite.op b) • j_op := by
              apply MulOpposite.unop_injective
              simp [smul_eq_mul, mul_assoc]
            rw [h1]
            exact J₀.smul_mem _ hj_mem⟩
        map_add' := fun x y => Subtype.ext (add_mul x.1 y.1 _)
        map_smul' := fun r x => Subtype.ext (by
          change (r * x.1) * MulOpposite.op (j_op.unop * b) =
            r * (x.1 * MulOpposite.op (j_op.unop * b))
          rw [mul_assoc]) }
    let K : Submodule Aᵐᵒᵖ Aᵐᵒᵖ := Submodule.map L.subtype (LinearMap.ker ψ)
    have hK_not_ess : ¬ ∀ W : Submodule Aᵐᵒᵖ Aᵐᵒᵖ, W ≤ L → W ≠ ⊥ → K ⊓ W ≠ ⊥ := by
      intro hessK
      -- Show l_op * op (j_op.unop * b) has essential left annihilator in Aᵐᵒᵖ, contradicting Z_l(Aᵐᵒᵖ) = 0.
      let z : Aᵐᵒᵖ := l_op * MulOpposite.op (j_op.unop * b)
      have hz0 : z ≠ 0 := by
        intro h0
        apply hb
        have h := congrArg MulOpposite.unop h0
        simpa [z, mul_assoc] using h
      have hz_sing : ∀ U : Submodule Aᵐᵒᵖ Aᵐᵒᵖ, U ≠ ⊥ → lAnn z ⊓ U ≠ ⊥ := by
        intro U hU
        let Ul : Submodule Aᵐᵒᵖ Aᵐᵒᵖ := Submodule.map (LinearMap.mulRight Aᵐᵒᵖ l_op) U
        have hUl_le : Ul ≤ L := by
          rintro _ ⟨u, _, rfl⟩
          exact L.smul_mem u hl_mem
        by_cases hUl0 : Ul = ⊥
        · have hle : U ≤ lAnn z := by
            intro u hu
            have h0 : u * l_op ∈ Ul := ⟨u, hu, rfl⟩
            rw [hUl0, Submodule.mem_bot] at h0
            change u * (l_op * MulOpposite.op (j_op.unop * b)) = 0
            rw [← mul_assoc, h0, zero_mul]
          rw [inf_eq_right.mpr hle]
          exact hU
        · have hKW := hessK Ul hUl_le hUl0
          rw [Submodule.ne_bot_iff] at hKW
          obtain ⟨y, ⟨⟨⟨y', hy'L⟩, hy'ker, rfl⟩, ⟨u, huU, huy⟩⟩, hy0⟩ := hKW
          rw [Submodule.ne_bot_iff]
          refine ⟨u, ⟨?_, huU⟩, ?_⟩
          · change u * (l_op * MulOpposite.op (j_op.unop * b)) = 0
            rw [← mul_assoc]
            have h1 : u * l_op = y' := huy
            rw [h1]
            exact congrArg Subtype.val hy'ker
          · intro hu0
            apply hy0
            have huy' : u * l_op = y' := huy
            change y' = 0
            rw [← huy', hu0, zero_mul]
      exact hz0 (left_singular_eq_zero hsp_op z hz_sing)
    push Not at hK_not_ess
    obtain ⟨L₁, hL₁L, hL₁ne, hKL₁⟩ := hK_not_ess
    refine ⟨L₁, hL₁L, hL₁ne, φ₀.comp (ψ.comp (Submodule.inclusion hL₁L)), ?_⟩
    intro x y hxy
    have hψxy := hφ₀_inj hxy
    have hsub_ker : Submodule.inclusion hL₁L (x - y) ∈ LinearMap.ker ψ := by
      rw [LinearMap.mem_ker, map_sub, map_sub, sub_eq_zero]
      exact hψxy
    have hmem : (x - y).1 ∈ K ⊓ L₁ :=
      ⟨⟨Submodule.inclusion hL₁L (x - y), hsub_ker, rfl⟩, (x - y).2⟩
    rw [hKL₁, Submodule.mem_bot] at hmem
    exact Subtype.ext (sub_eq_zero.mp hmem)
  -- Step 3: take a maximal right ideal E of Aᵐᵒᵖ that embeds into Fin m → T for some m.
  let S_emb : Set (Submodule Aᵐᵒᵖ Aᵐᵒᵖ) :=
    {E : Submodule Aᵐᵒᵖ Aᵐᵒᵖ | ∃ (m : ℕ) (f : E →ₗ[Aᵐᵒᵖ] (Fin m → T)), Function.Injective f}
  have hS_ne : S_emb.Nonempty :=
    ⟨⊥, 0, 0, fun x y _ => Subtype.ext (by
      have hx : x.1 = 0 := x.2
      have hy : y.1 = 0 := y.2
      rw [hx, hy])⟩
  obtain ⟨E, ⟨m, fE, hfE_inj⟩, hEmax⟩ :=
    set_has_maximal_iff_noetherian.mpr (inferInstance : IsNoetherian Aᵐᵒᵖ Aᵐᵒᵖ) S_emb hS_ne
  have hE_ess : ∀ L : Submodule Aᵐᵒᵖ Aᵐᵒᵖ, L ≠ ⊥ → E ⊓ L ≠ ⊥ := by
    intro L hL hdisj
    obtain ⟨L₁, hL₁L, hL₁ne, f₁, hf₁_inj⟩ := hsub_embed L hL
    have hdisj₁ : E ⊓ L₁ = ⊥ := by
      rw [eq_bot_iff, ← hdisj]
      exact inf_le_inf_left E hL₁L
    let eProd : (E × L₁) ≃ₗ[Aᵐᵒᵖ] ↥(E ⊔ L₁) :=
      LinearEquiv.ofBijective
        (LinearMap.coprod (Submodule.inclusion (le_sup_left : E ≤ E ⊔ L₁))
          (Submodule.inclusion (le_sup_right : L₁ ≤ E ⊔ L₁)))
        ⟨fun ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ h => by
          have hval : x₁.1 - x₂.1 = y₂.1 - y₁.1 := by
            have h1 : x₁.1 + y₁.1 = x₂.1 + y₂.1 := congrArg Subtype.val h
            apply eq_of_sub_eq_zero
            calc (x₁.1 - x₂.1) - (y₂.1 - y₁.1) = (x₁.1 + y₁.1) - (x₂.1 + y₂.1) := by abel
              _ = 0 := sub_eq_zero.mpr h1
          have hmem : x₁.1 - x₂.1 ∈ E ⊓ L₁ :=
            ⟨E.sub_mem x₁.2 x₂.2, hval ▸ L₁.sub_mem y₂.2 y₁.2⟩
          rw [hdisj₁, Submodule.mem_bot] at hmem
          have hx : x₁ = x₂ := Subtype.ext (sub_eq_zero.mp hmem)
          have hy : y₁ = y₂ := Subtype.ext (sub_eq_zero.mp (hval.symm.trans hmem)).symm
          exact Prod.ext hx hy,
        fun ⟨z, hz⟩ => by
          obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.mp hz
          exact ⟨(⟨x, hx⟩, ⟨y, hy⟩), rfl⟩⟩
    let g : (E × L₁) →ₗ[Aᵐᵒᵖ] (Fin (m + 1) → T) :=
      { toFun := fun p => Fin.snoc (fE p.1) (f₁ p.2)
        map_add' := fun p₁ p₂ => by
          ext i
          refine Fin.lastCases ?_ (fun j => ?_) i
          · simp
          · simp
        map_smul' := fun r p => by
          ext i
          refine Fin.lastCases ?_ (fun j => ?_) i
          · simp
          · simp }
    have hg_inj : Function.Injective g := by
      intro p₁ p₂ h
      have h2 : f₁ p₁.2 = f₁ p₂.2 := by
        have := congrFun h (Fin.last m)
        simpa [g] using this
      have h1 : fE p₁.1 = fE p₂.1 := by
        ext j
        have := congrFun h j.castSucc
        simpa [g] using this
      exact Prod.ext (hfE_inj h1) (hf₁_inj h2)
    have hEL₁_mem : E ⊔ L₁ ∈ S_emb :=
      ⟨m + 1, g.comp eProd.symm.toLinearMap, hg_inj.comp eProd.symm.injective⟩
    have hElt : E < E ⊔ L₁ := by
      refine lt_of_le_of_ne le_sup_left ?_
      intro heq
      have hle : L₁ ≤ E := by rw [heq]; exact le_sup_right
      have hbot : L₁ ≤ ⊥ := by rw [← hdisj₁]; exact le_inf hle le_rfl
      exact hL₁ne (le_bot_iff.mp hbot)
    exact hEmax (E ⊔ L₁) hEL₁_mem hElt
  -- Step 4: E contains a regular element c₀, giving e ∈ (Fin m → T) with trivial right annihilator.
  obtain ⟨c₀_op, hc₀E, hc₀_op_reg⟩ := exists_right_regular_of_essential hsp_op E hE_ess
  let e : Fin m → T := fE ⟨c₀_op, hc₀E⟩
  have he_ann : ∀ r : Aᵐᵒᵖ, r • e = 0 → r = 0 := by
    intro r hr
    have h1 : fE (r • ⟨c₀_op, hc₀E⟩) = fE 0 := by
      rw [map_smul, map_zero]; exact hr
    have h2 : r * c₀_op = 0 := congrArg Subtype.val (hfE_inj h1)
    exact hc₀_op_reg r h2
  -- Step 5: show every right-regular s : A has a left inverse r * s = 1.
  have hunit : ∀ s : A, (∀ x : A, x * s = 0 → x = 0) → ∃ r : A, r * s = 1 := by
    intro s hs
    have hs_bij : Function.Bijective (fun v : Fin m → T => MulOpposite.op s • v) := by
      constructor
      · intro v₁ v₂ h
        ext i
        exact (hdiv s hs).1 (congrFun h i)
      · intro v
        refine ⟨fun i => Classical.choose ((hdiv s hs).2 (v i)), ?_⟩
        ext i
        exact Classical.choose_spec ((hdiv s hs).2 (v i))
    let invS : (Fin m → T) → (Fin m → T) := fun v => Classical.choose (hs_bij.2 v)
    have hinvS : ∀ v, MulOpposite.op s • invS v = v := fun v => Classical.choose_spec (hs_bij.2 v)
    let seq : ℕ → (Fin m → T) := fun k => Nat.rec e (fun _ prev => invS prev) k
    have hseq_step : ∀ k, MulOpposite.op s • seq (k + 1) = seq k := fun k => hinvS (seq k)
    have hseq_pow : ∀ k, MulOpposite.op (s ^ k) • seq k = e := by
      intro k
      induction k with
      | zero => simp [seq]
      | succ k ih =>
        rw [pow_succ', MulOpposite.op_mul, mul_smul, hseq_step, ih]
    let chain : ℕ →o Submodule Aᵐᵒᵖ (Fin m → T) :=
      ⟨fun k => Submodule.span Aᵐᵒᵖ ({seq k} : Set (Fin m → T)), fun k₁ k₂ hk => by
        obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
        induction d with
        | zero => exact le_rfl
        | succ d ihd =>
          refine le_trans (ihd (Nat.le_add_right k₁ d)) ?_
          rw [Submodule.span_singleton_le_iff_mem]
          rw [← hseq_step (k₁ + d)]
          exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)⟩
    have hNoeth : IsNoetherian Aᵐᵒᵖ (Fin m → T) := inferInstance
    obtain ⟨j, hj⟩ := monotone_stabilizes_iff_noetherian.mpr hNoeth chain
    have hj_mem : seq (j + 1) ∈ Submodule.span Aᵐᵒᵖ ({seq j} : Set (Fin m → T)) := by
      change seq (j + 1) ∈ chain j
      rw [hj (j + 1) (Nat.le_succ j)]
      exact Submodule.subset_span rfl
    rw [Submodule.mem_span_singleton] at hj_mem
    obtain ⟨r_op, hr_eq⟩ := hj_mem
    -- (op s * r_op - 1) • seq j = 0, i.e., op (r_op.unop * s - 1) • seq j = 0
    let y : A := r_op.unop * s - 1
    have hy_kill : MulOpposite.op y • seq j = 0 := by
      have h1 : MulOpposite.op (r_op.unop * s) • seq j = seq j := by
        rw [MulOpposite.op_mul, mul_smul, MulOpposite.op_unop, hr_eq, hseq_step]
      change MulOpposite.op (r_op.unop * s - 1) • seq j = 0
      rw [MulOpposite.op_sub, sub_smul, h1, MulOpposite.op_one, one_smul, sub_self]
    obtain ⟨u, c, hc_reg, hyc⟩ := right_ore_of_semiprime hsp y (s ^ j) (regular_pow hs j)
    have heu : MulOpposite.op u • e = 0 := by
      calc MulOpposite.op u • e
          = MulOpposite.op u • (MulOpposite.op (s ^ j) • seq j) := by rw [hseq_pow]
        _ = MulOpposite.op (s ^ j * u) • seq j := by rw [← mul_smul, ← MulOpposite.op_mul]
        _ = MulOpposite.op (y * c) • seq j := by rw [hyc]
        _ = MulOpposite.op c • (MulOpposite.op y • seq j) := by rw [MulOpposite.op_mul, mul_smul]
        _ = 0 := by rw [hy_kill, smul_zero]
    have hu0 : u = 0 := congrArg MulOpposite.unop (he_ann (MulOpposite.op u) heu)
    rw [hu0, mul_zero] at hyc
    have hy0 : y = 0 := hc_reg y hyc
    exact ⟨r_op.unop, sub_eq_zero.mp hy0⟩
  -- Step 6: every essential left ideal of A is ⊤, so Submodule A A is complemented, contradicting hnotss.
  have hess_top : ∀ E' : Submodule A A, (∀ L : Submodule A A, L ≠ ⊥ → E' ⊓ L ≠ ⊥) → E' = ⊤ := by
    intro E' hE'
    obtain ⟨s, hsE', hs_reg⟩ := exists_right_regular_of_essential hsp E' hE'
    obtain ⟨r, hrs⟩ := hunit s hs_reg
    rw [eq_top_iff]
    intro x _
    have h1 : x = (x * r) * s := by rw [mul_assoc, hrs, mul_one]
    rw [h1]
    exact E'.smul_mem (x * r) hsE'
  have hcomp : ComplementedLattice (Submodule A A) := by
    refine ⟨fun I => ?_⟩
    obtain ⟨K, hdisj, hess⟩ := exists_essential_disjoint I
    refine ⟨K, disjoint_iff.mpr hdisj, codisjoint_iff.mpr (hess_top (I ⊔ K) hess)⟩
  exact hnotss ((isSemisimpleModule_iff A A).mpr hcomp)

end GoldieOre

section QuotientWrappers

/-- Wrapper restricting an `(R ⧸ P)`-module `X` to a left `R`-module without scalar diamonds. -/
private structure ResMod {R : Type} [Ring R] (P : Ideal R) [P.IsTwoSided] (X : Type) : Type where
  val : X

namespace ResMod

variable {R : Type} [Ring R] {P : Ideal R} [P.IsTwoSided]

private lemma ext {X : Type} {a b : ResMod P X} (h : a.val = b.val) : a = b := by
  cases a; cases b; congr

private instance {X : Type} [AddCommGroup X] : AddCommGroup (ResMod P X) where
  add a b := ⟨a.val + b.val⟩
  zero := ⟨0⟩
  neg a := ⟨-a.val⟩
  nsmul n a := ⟨n • a.val⟩
  zsmul n a := ⟨n • a.val⟩
  add_assoc a b c := ext (add_assoc _ _ _)
  zero_add a := ext (zero_add _)
  add_zero a := ext (add_zero _)
  nsmul_zero a := ext (zero_smul _ _)
  nsmul_succ n a := ext (by
    change (n + 1) • a.val = n • a.val + a.val
    rw [add_smul, one_smul])
  zsmul_zero' a := ext (zero_smul _ _)
  zsmul_succ' n a := ext (by
    change (Int.ofNat n.succ) • a.val = (Int.ofNat n) • a.val + a.val
    rw [Int.ofNat_eq_natCast, Nat.cast_succ, add_smul, one_smul]; rfl)
  zsmul_neg' n a := ext (by
    change (Int.negSucc n) • a.val = -((Int.ofNat n.succ) • a.val)
    rw [Int.negSucc_eq, neg_smul, Int.ofNat_eq_natCast, Nat.cast_succ])
  neg_add_cancel a := ext (neg_add_cancel _)
  add_comm a b := ext (add_comm _ _)

private instance {X : Type} [AddCommGroup X] [Module (R ⧸ P) X] : Module R (ResMod P X) where
  smul r a := ⟨Ideal.Quotient.mk P r • a.val⟩
  one_smul a := ext (by
    change Ideal.Quotient.mk P 1 • a.val = a.val
    rw [map_one, one_smul])
  mul_smul r s a := ext (by
    change Ideal.Quotient.mk P (r * s) • a.val = Ideal.Quotient.mk P r • (Ideal.Quotient.mk P s • a.val)
    rw [map_mul, mul_smul])
  smul_zero r := ext (by
    change Ideal.Quotient.mk P r • (0 : X) = 0
    rw [smul_zero])
  smul_add r a b := ext (by
    change Ideal.Quotient.mk P r • (a.val + b.val) = Ideal.Quotient.mk P r • a.val + Ideal.Quotient.mk P r • b.val
    rw [smul_add])
  add_smul r s a := ext (by
    change Ideal.Quotient.mk P (r + s) • a.val = Ideal.Quotient.mk P r • a.val + Ideal.Quotient.mk P s • a.val
    rw [map_add, add_smul])
  zero_smul a := ext (by
    change Ideal.Quotient.mk P 0 • a.val = 0
    rw [map_zero, zero_smul])

private def map {X Y : Type} [AddCommGroup X] [Module (R ⧸ P) X]
    [AddCommGroup Y] [Module (R ⧸ P) Y] (f : X →ₗ[R ⧸ P] Y) :
    ResMod P X →ₗ[R] ResMod P Y where
  toFun a := ⟨f a.val⟩
  map_add' _ _ := ext (map_add f _ _)
  map_smul' r a := ext (map_smul f (Ideal.Quotient.mk P r) a.val)

private lemma shortExact_submodule {X : Type} [AddCommGroup X] [Module (R ⧸ P) X]
    (U : Submodule (R ⧸ P) X) :
    (ShortComplex.moduleCatMk (map (P := P) U.subtype) (map (P := P) U.mkQ) (by
      ext a
      exact ext (by change U.mkQ a.val.1 = 0; simp))).ShortExact := by
  refine ModuleCat.shortComplex_shortExact _ ?_ ?_ ?_
  · intro a
    simp only [Set.mem_range]
    constructor
    · intro h
      have h0 : U.mkQ a.val = 0 := congrArg ResMod.val h
      have hmem : a.val ∈ U := (Submodule.Quotient.mk_eq_zero U).mp h0
      exact ⟨⟨⟨a.val, hmem⟩⟩, rfl⟩
    · rintro ⟨⟨u⟩, rfl⟩
      exact ext (by change U.mkQ u.1 = 0; simp)
  · intro a b hab
    exact ext (Subtype.ext (congrArg ResMod.val hab))
  · intro b
    obtain ⟨x, hx⟩ := Submodule.mkQ_surjective U b.val
    exact ⟨⟨x⟩, ext hx⟩

private lemma finite_of_finite {X : Type} [AddCommGroup X] [Module (R ⧸ P) X]
    [hX : Module.Finite (R ⧸ P) X] : Module.Finite R (ResMod P X) := by
  classical
  obtain ⟨s, hs⟩ := hX.fg_top
  refine Module.Finite.of_fg_top ⟨s.image ResMod.mk, ?_⟩
  rw [eq_top_iff]
  intro ⟨x⟩ _
  have hx : x ∈ Submodule.span (R ⧸ P) (s : Set X) := hs.symm ▸ Submodule.mem_top
  refine Submodule.span_induction (p := fun y _ => (⟨y⟩ : ResMod P X) ∈ Submodule.span R ((s.image ResMod.mk : Finset (ResMod P X)) : Set (ResMod P X))) ?_ ?_ ?_ ?_ hx
  · intro y hy
    exact Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_coe.mp hy)))
  · exact Submodule.zero_mem _
  · intro y₁ y₂ _ _ hy₁ hy₂
    exact Submodule.add_mem _ hy₁ hy₂
  · intro q y _ hy
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective q
    exact Submodule.smul_mem _ r hy

private lemma isArtinian_of_isArtinian {X : Type} [AddCommGroup X] [Module (R ⧸ P) X]
    [IsArtinian (R ⧸ P) X] : IsArtinian R (ResMod P X) := by
  rw [isArtinian_iff R (ResMod P X)]
  let φ : Submodule R (ResMod P X) ↪o Submodule (R ⧸ P) X :=
    { toFun := fun U =>
        { carrier := {x : X | (⟨x⟩ : ResMod P X) ∈ U}
          add_mem' := fun hx hy => U.add_mem hx hy
          zero_mem' := U.zero_mem
          smul_mem' := fun q _ hx => by
            obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective q
            exact U.smul_mem r hx }
      inj' := fun U V h => by
        ext ⟨x⟩
        exact Set.ext_iff.mp (congrArg SetLike.coe h) x
      map_rel_iff' := fun {U V} => ⟨fun h ⟨x⟩ hx => h hx, fun h x hx => h hx⟩ }
  exact RelEmbedding.wellFounded φ.ltEmbedding ((isArtinian_iff (R ⧸ P) X).mp inferInstance)

private def equivSelf : ResMod P (R ⧸ P) ≃ₗ[R] (R ⧸ P) where
  toFun a := a.val
  invFun x := ⟨x⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' r a := by
    change Ideal.Quotient.mk P r * a.val = r • a.val
    induction a.val using Quotient.inductionOn' with
    | h s => rfl

end ResMod

/-- Wrapper viewing a left `R`-module `M` annihilated by `P` as a left `(R ⧸ P)`-module. -/
private structure QuotMod {R : Type} [Ring R] (P : Ideal R) [P.IsTwoSided] (M : Type) : Type where
  val : M

namespace QuotMod

variable {R : Type} [Ring R] {P : Ideal R} [P.IsTwoSided]

private lemma ext {M : Type} {a b : QuotMod P M} (h : a.val = b.val) : a = b := by
  cases a; cases b; congr

private instance {M : Type} [AddCommGroup M] : AddCommGroup (QuotMod P M) where
  add a b := ⟨a.val + b.val⟩
  zero := ⟨0⟩
  neg a := ⟨-a.val⟩
  nsmul n a := ⟨n • a.val⟩
  zsmul n a := ⟨n • a.val⟩
  add_assoc a b c := ext (add_assoc _ _ _)
  zero_add a := ext (zero_add _)
  add_zero a := ext (add_zero _)
  nsmul_zero a := ext (zero_smul _ _)
  nsmul_succ n a := ext (by
    change (n + 1) • a.val = n • a.val + a.val
    rw [add_smul, one_smul])
  zsmul_zero' a := ext (zero_smul _ _)
  zsmul_succ' n a := ext (by
    change (Int.ofNat n.succ) • a.val = (Int.ofNat n) • a.val + a.val
    rw [Int.ofNat_eq_natCast, Nat.cast_succ, add_smul, one_smul]; rfl)
  zsmul_neg' n a := ext (by
    change (Int.negSucc n) • a.val = -((Int.ofNat n.succ) • a.val)
    rw [Int.negSucc_eq, neg_smul, Int.ofNat_eq_natCast, Nat.cast_succ])
  neg_add_cancel a := ext (neg_add_cancel _)
  add_comm a b := ext (add_comm _ _)

private def mkModule {M : Type} [AddCommGroup M] [Module R M]
    (hP : ∀ r ∈ P, ∀ m : M, r • m = 0) : Module (R ⧸ P) (QuotMod P M) where
  smul q a := ⟨Quotient.liftOn' q (fun r => r • a.val) fun r₁ r₂ h => by
    have hsub : r₁ - r₂ ∈ P := (Submodule.quotientRel_def P).mp h
    have h0 : (r₁ - r₂) • a.val = 0 := hP (r₁ - r₂) hsub a.val
    rw [sub_smul, sub_eq_zero] at h0
    exact h0⟩
  one_smul a := ext (one_smul R a.val)
  mul_smul q₁ q₂ a := by
    induction q₁ using Quotient.inductionOn' with
    | h r₁ =>
      induction q₂ using Quotient.inductionOn' with
      | h r₂ => exact ext (mul_smul r₁ r₂ a.val)
  smul_zero q := by
    induction q using Quotient.inductionOn' with
    | h r => exact ext (smul_zero r)
  smul_add q a b := by
    induction q using Quotient.inductionOn' with
    | h r => exact ext (smul_add r a.val b.val)
  add_smul q₁ q₂ a := by
    induction q₁ using Quotient.inductionOn' with
    | h r₁ =>
      induction q₂ using Quotient.inductionOn' with
      | h r₂ => exact ext (add_smul r₁ r₂ a.val)
  zero_smul a := ext (zero_smul R a.val)

private def resEquiv {M : Type} [AddCommGroup M] [Module R M]
    (hP : ∀ r ∈ P, ∀ m : M, r • m = 0) :
    letI : Module (R ⧸ P) (QuotMod P M) := mkModule hP
    ResMod P (QuotMod P M) ≃ₗ[R] M := by
  letI : Module (R ⧸ P) (QuotMod P M) := mkModule hP
  exact
    { toFun := fun a => a.val.val
      invFun := fun m => ⟨⟨m⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

private lemma finite_of_finite {M : Type} [AddCommGroup M] [Module R M]
    [hM : Module.Finite R M] (hP : ∀ r ∈ P, ∀ m : M, r • m = 0) :
    letI : Module (R ⧸ P) (QuotMod P M) := mkModule hP
    Module.Finite (R ⧸ P) (QuotMod P M) := by
  classical
  letI : Module (R ⧸ P) (QuotMod P M) := mkModule hP
  obtain ⟨s, hs⟩ := hM.fg_top
  refine Module.Finite.of_fg_top ⟨s.image QuotMod.mk, ?_⟩
  rw [eq_top_iff]
  intro ⟨x⟩ _
  have hx : x ∈ Submodule.span R (s : Set M) := hs.symm ▸ Submodule.mem_top
  refine Submodule.span_induction (p := fun y _ => (⟨y⟩ : QuotMod P M) ∈ Submodule.span (R ⧸ P) ((s.image QuotMod.mk : Finset (QuotMod P M)) : Set (QuotMod P M))) ?_ ?_ ?_ ?_ hx
  · intro y hy
    exact Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_coe.mp hy)))
  · exact Submodule.zero_mem _
  · intro y₁ y₂ _ _ hy₁ hy₂
    exact Submodule.add_mem _ hy₁ hy₂
  · intro r y _ hy
    exact Submodule.smul_mem _ (Ideal.Quotient.mk P r) hy

end QuotMod

private lemma isNoetherianRing_quot {R : Type} [Ring R] [IsNoetherianRing R]
    (P : Ideal R) [P.IsTwoSided] : IsNoetherianRing (R ⧸ P) := by
  let f : R →ₛₗ[Ideal.Quotient.mk P] (R ⧸ P) :=
    { toFun := Ideal.Quotient.mk P
      map_add' := map_add _
      map_smul' := fun r x => by simp [smul_eq_mul, map_mul] }
  have hrange : LinearMap.range f = ⊤ :=
    LinearMap.range_eq_top.mpr Ideal.Quotient.mk_surjective
  exact isNoetherian_of_surjective f hrange

private lemma isNoetherianRing_quot_op {R : Type} [Ring R] [IsNoetherianRing Rᵐᵒᵖ]
    (P : Ideal R) [P.IsTwoSided] : IsNoetherianRing (R ⧸ P)ᵐᵒᵖ := by
  let σ : Rᵐᵒᵖ →+* (R ⧸ P)ᵐᵒᵖ :=
    { toFun := fun a => MulOpposite.op (Ideal.Quotient.mk P a.unop)
      map_one' := by simp
      map_mul' := fun a b => by simp [map_mul]
      map_zero' := by simp
      map_add' := fun a b => by simp [map_add] }
  have hσ_surj : Function.Surjective σ := fun y => by
    obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective y.unop
    exact ⟨MulOpposite.op r, MulOpposite.unop_injective (by simpa [σ] using hr)⟩
  haveI : RingHomSurjective σ := ⟨hσ_surj⟩
  let f : Rᵐᵒᵖ →ₛₗ[σ] (R ⧸ P)ᵐᵒᵖ :=
    { toFun := σ
      map_add' := map_add σ
      map_smul' := fun a b => by simp [smul_eq_mul, map_mul] }
  exact isNoetherian_of_surjective f (LinearMap.range_eq_top.mpr hσ_surj)

end QuotientWrappers

section FreeResolutionHomology

/-- A recursive step of a finitely generated free resolution over `Rᵐᵒᵖ`. -/
private structure SyzData (R : Type) [Ring R] [IsNoetherianRing Rᵐᵒᵖ] : Type 1 where
  K : Type
  instAdd : AddCommGroup K
  instMod : Module Rᵐᵒᵖ K
  instFin : Module.Finite Rᵐᵒᵖ K
  d : ℕ
  π : (Fin d → Rᵐᵒᵖ) →ₗ[Rᵐᵒᵖ] K
  hπ : Function.Surjective π

private noncomputable def mkSyzData {R : Type} [Ring R] [IsNoetherianRing Rᵐᵒᵖ]
    (K : Type) [AddCommGroup K] [Module Rᵐᵒᵖ K] [Module.Finite Rᵐᵒᵖ K] : SyzData R :=
  let ex := Module.Finite.exists_fin' Rᵐᵒᵖ K
  { K := K
    instAdd := inferInstance
    instMod := inferInstance
    instFin := inferInstance
    d := Classical.choose ex
    π := Classical.choose (Classical.choose_spec ex)
    hπ := Classical.choose_spec (Classical.choose_spec ex) }

private noncomputable def nextSyz {R : Type} [Ring R] [IsNoetherianRing Rᵐᵒᵖ]
    (s : SyzData R) : SyzData R :=
  letI := s.instAdd
  letI := s.instMod
  letI := s.instFin
  mkSyzData (LinearMap.ker s.π)

private noncomputable def syzAt (R : Type) [Ring R] [IsNoetherianRing Rᵐᵒᵖ]
    (M : Type) [AddCommGroup M] [Module Rᵐᵒᵖ M] [Module.Finite Rᵐᵒᵖ M] : ℕ → SyzData R
  | 0 => mkSyzData M
  | k + 1 => nextSyz (syzAt R M k)

private noncomputable def syzDiff (R : Type) [Ring R] [IsNoetherianRing Rᵐᵒᵖ]
    (M : Type) [AddCommGroup M] [Module Rᵐᵒᵖ M] [Module.Finite Rᵐᵒᵖ M] (k : ℕ) :
    (Fin (syzAt R M (k + 1)).d → Rᵐᵒᵖ) →ₗ[Rᵐᵒᵖ] (Fin (syzAt R M k).d → Rᵐᵒᵖ) :=
  letI := (syzAt R M k).instAdd
  letI := (syzAt R M k).instMod
  (LinearMap.ker (syzAt R M k).π).subtype.comp (syzAt R M (k + 1)).π

private lemma syzDiff_comp_eq_zero {R : Type} [Ring R] [IsNoetherianRing Rᵐᵒᵖ]
    (M : Type) [AddCommGroup M] [Module Rᵐᵒᵖ M] [Module.Finite Rᵐᵒᵖ M] (k : ℕ) :
    (syzDiff R M k).comp (syzDiff R M (k + 1)) = 0 := by
  letI := (syzAt R M k).instAdd
  letI := (syzAt R M k).instMod
  letI := (syzAt R M (k + 1)).instAdd
  letI := (syzAt R M (k + 1)).instMod
  apply LinearMap.ext
  intro v
  change (((syzAt R M (k + 1)).π ((syzAt R M (k + 2)).π v).1)).1 = 0
  have h0 : (syzAt R M (k + 1)).π ((syzAt R M (k + 2)).π v).1 = 0 :=
    ((syzAt R M (k + 2)).π v).2
  rw [h0]
  rfl

/-- Applying an `Rᵐᵒᵖ`-linear matrix map `A : (Fin p → Rᵐᵒᵖ) →ₗ[Rᵐᵒᵖ] (Fin q → Rᵐᵒᵖ)`
to a left `R`-module `X`. -/
private def matApply {R : Type} [Ring R] {p q : ℕ}
    (A : (Fin p → Rᵐᵒᵖ) →ₗ[Rᵐᵒᵖ] (Fin q → Rᵐᵒᵖ))
    (X : Type) [AddCommGroup X] [Module R X] :
    (Fin p → X) →+ (Fin q → X) where
  toFun w j := ∑ i : Fin p, (A (Pi.single i (1 : Rᵐᵒᵖ)) j).unop • w i
  map_zero' := by ext j; simp
  map_add' w₁ w₂ := by ext j; simp [smul_add, Finset.sum_add_distrib]

private lemma matApply_comp {R : Type} [Ring R] {p q r : ℕ}
    (A : (Fin p → Rᵐᵒᵖ) →ₗ[Rᵐᵒᵖ] (Fin q → Rᵐᵒᵖ))
    (B : (Fin q → Rᵐᵒᵖ) →ₗ[Rᵐᵒᵖ] (Fin r → Rᵐᵒᵖ))
    (X : Type) [AddCommGroup X] [Module R X] :
    matApply (B.comp A) X = (matApply B X).comp (matApply A X) := by
  apply AddMonoidHom.ext
  intro w
  funext k
  change ∑ i : Fin p, (B (A (Pi.single i 1)) k).unop • w i =
    ∑ j : Fin q, (B (Pi.single j 1) k).unop • (∑ i : Fin p, (A (Pi.single i 1) j).unop • w i)
  simp_rw [Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hdecomp : A (Pi.single i (1 : Rᵐᵒᵖ)) =
      ∑ j : Fin q, A (Pi.single i (1 : Rᵐᵒᵖ)) j • Pi.single j (1 : Rᵐᵒᵖ) :=
    (OpCharDual.eq_sum_single (A (Pi.single i (1 : Rᵐᵒᵖ)))).symm
  have hB : B (A (Pi.single i (1 : Rᵐᵒᵖ))) k =
      ∑ j : Fin q, A (Pi.single i (1 : Rᵐᵒᵖ)) j * B (Pi.single j (1 : Rᵐᵒᵖ)) k := by
    conv_lhs => rw [hdecomp]
    rw [map_sum]
    simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul]
  have hunop : (∑ j : Fin q, A (Pi.single i (1 : Rᵐᵒᵖ)) j * B (Pi.single j (1 : Rᵐᵒᵖ)) k).unop =
      ∑ j : Fin q, (A (Pi.single i (1 : Rᵐᵒᵖ)) j * B (Pi.single j (1 : Rᵐᵒᵖ)) k).unop :=
    map_sum MulOpposite.opAddEquiv.symm _ _
  rw [hB, hunop, Finset.sum_smul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [MulOpposite.unop_mul]

private lemma matApply_zero {R : Type} [Ring R] {p q : ℕ}
    (X : Type) [AddCommGroup X] [Module R X] :
    matApply (0 : (Fin p → Rᵐᵒᵖ) →ₗ[Rᵐᵒᵖ] (Fin q → Rᵐᵒᵖ)) X = 0 := by
  ext w j; simp [matApply]

private lemma matApply_natural {R : Type} [Ring R] {p q : ℕ}
    (A : (Fin p → Rᵐᵒᵖ) →ₗ[Rᵐᵒᵖ] (Fin q → Rᵐᵒᵖ))
    {X Y : Type} [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module R Y]
    (φ : X →ₗ[R] Y) (w : Fin p → X) (j : Fin q) :
    matApply A Y (fun i => φ (w i)) j = φ (matApply A X w j) := by
  simp [matApply, map_sum, LinearMap.map_smul]

/-- Identifying `Rᵐᵒᵖ`-linear maps `(Fin p → Rᵐᵒᵖ) →ₗ[Rᵐᵒᵖ] LeftCharDual R X` with
characters of `Fin p → X`. -/
private def freeHomToChar {R : Type} [Ring R] {p : ℕ} {X : Type} [AddCommGroup X] [Module R X]
    (h : (Fin p → Rᵐᵒᵖ) →ₗ[Rᵐᵒᵖ] LeftCharDual R X) : CharacterModule (Fin p → X) where
  toFun w := ∑ i : Fin p, (h (Pi.single i 1)).toChar (w i)
  map_zero' := by simp
  map_add' w₁ w₂ := by simp [map_add, Finset.sum_add_distrib]

private def charToFreeHom {R : Type} [Ring R] {p : ℕ} {X : Type} [AddCommGroup X] [Module R X]
    (χ : CharacterModule (Fin p → X)) : (Fin p → Rᵐᵒᵖ) →ₗ[Rᵐᵒᵖ] LeftCharDual R X where
  toFun v :=
    ⟨{ toFun := fun x => ∑ i : Fin p, χ (Pi.single i ((v i).unop • x))
       map_zero' := by simp
       map_add' := fun x y => by simp [smul_add, Pi.single_add, map_add, Finset.sum_add_distrib] }⟩
  map_add' v₁ v₂ := LeftCharDual.ext fun x => by
    change ∑ i : Fin p, χ (Pi.single (M := fun _ => X) i ((v₁ i + v₂ i).unop • x)) =
      ∑ i : Fin p, χ (Pi.single (M := fun _ => X) i ((v₁ i).unop • x)) +
      ∑ i : Fin p, χ (Pi.single (M := fun _ => X) i ((v₂ i).unop • x))
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [MulOpposite.unop_add, add_smul, Pi.single_add, map_add]
  map_smul' a v := LeftCharDual.ext fun x => by
    change ∑ i : Fin p, χ (Pi.single (M := fun _ => X) i ((a * v i).unop • x)) =
      ∑ i : Fin p, χ (Pi.single (M := fun _ => X) i ((v i).unop • (a.unop • x)))
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [MulOpposite.unop_mul, mul_smul]

private lemma freeHomToChar_charToFreeHom {R : Type} [Ring R] {p : ℕ} {X : Type}
    [AddCommGroup X] [Module R X] (χ : CharacterModule (Fin p → X)) :
    freeHomToChar (charToFreeHom (R := R) χ) = χ := by
  apply AddMonoidHom.ext
  intro w
  change ∑ i : Fin p, ∑ j : Fin p,
    χ (Pi.single (M := fun _ => X) j ((Pi.single (M := fun _ => Rᵐᵒᵖ) i (1 : Rᵐᵒᵖ) j).unop • w i)) = χ w
  have hinner : ∀ i : Fin p,
      ∑ j : Fin p,
        χ (Pi.single (M := fun _ => X) j ((Pi.single (M := fun _ => Rᵐᵒᵖ) i (1 : Rᵐᵒᵖ) j).unop • w i)) =
        χ (Pi.single (M := fun _ => X) i (w i)) := by
    intro i
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      simp [Pi.single_eq_of_ne hji]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  simp_rw [hinner, ← map_sum]
  congr 1
  ext k
  simp [Finset.sum_apply, Pi.single_apply]

private lemma charToFreeHom_freeHomToChar {R : Type} [Ring R] {p : ℕ} {X : Type}
    [AddCommGroup X] [Module R X] (h : (Fin p → Rᵐᵒᵖ) →ₗ[Rᵐᵒᵖ] LeftCharDual R X) :
    charToFreeHom (freeHomToChar h) = h := by
  apply LinearMap.ext
  intro v
  refine LeftCharDual.ext fun x => ?_
  change ∑ i : Fin p, ∑ j : Fin p,
    (h (Pi.single j 1)).toChar (Pi.single (M := fun _ => X) i ((v i).unop • x) j) = (h v).toChar x
  have hinner : ∀ i : Fin p,
      ∑ j : Fin p, (h (Pi.single j 1)).toChar (Pi.single (M := fun _ => X) i ((v i).unop • x) j) =
        (h (Pi.single i 1)).toChar ((v i).unop • x) := by
    intro i
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      simp [Pi.single_eq_of_ne hji]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  simp_rw [hinner]
  have hv : v = ∑ i : Fin p, v i • Pi.single i (1 : Rᵐᵒᵖ) := (OpCharDual.eq_sum_single v).symm
  conv_rhs => rw [hv, map_sum]
  simp_rw [map_smul]
  have hsum : ∀ (s : Finset (Fin p)) (g : Fin p → LeftCharDual R X),
      (∑ i ∈ s, g i).toChar x = ∑ i ∈ s, (g i).toChar x := by
    intro s g
    classical
    induction s using Finset.induction_on with
    | empty => rfl
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact congrArg ((g a).toChar x + ·) ih
  rw [hsum]
  rfl

private lemma freeHomToChar_comp {R : Type} [Ring R] {p q : ℕ} {X : Type}
    [AddCommGroup X] [Module R X]
    (A : (Fin p → Rᵐᵒᵖ) →ₗ[Rᵐᵒᵖ] (Fin q → Rᵐᵒᵖ))
    (f : (Fin q → Rᵐᵒᵖ) →ₗ[Rᵐᵒᵖ] LeftCharDual R X) :
    freeHomToChar (f.comp A) = (freeHomToChar f).comp (matApply A X) := by
  apply AddMonoidHom.ext
  intro w
  change ∑ i : Fin p, (f (A (Pi.single i 1))).toChar (w i) =
    ∑ j : Fin q, (f (Pi.single j 1)).toChar (∑ i : Fin p, (A (Pi.single i 1) j).unop • w i)
  simp_rw [map_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hdecomp : A (Pi.single i (1 : Rᵐᵒᵖ)) =
      ∑ j : Fin q, A (Pi.single i (1 : Rᵐᵒᵖ)) j • Pi.single j (1 : Rᵐᵒᵖ) :=
    (OpCharDual.eq_sum_single (A (Pi.single i (1 : Rᵐᵒᵖ)))).symm
  conv_lhs => rw [hdecomp, map_sum]
  have hsum : ∀ (s : Finset (Fin q)) (g : Fin q → LeftCharDual R X),
      (∑ j ∈ s, g j).toChar (w i) = ∑ j ∈ s, (g j).toChar (w i) := by
    intro s g
    classical
    induction s using Finset.induction_on with
    | empty => rfl
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact congrArg ((g a).toChar (w i) + ·) ih
  rw [hsum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul]
  rfl

private lemma subsingleton_ext_succ_iff_syz {R : Type} [Ring R] [IsNoetherianRing Rᵐᵒᵖ]
    (M : Type) [AddCommGroup M] [Module Rᵐᵒᵖ M] [Module.Finite Rᵐᵒᵖ M]
    (Y : ModuleCat.{0} Rᵐᵒᵖ) :
    ∀ m : ℕ,
      letI : HasExt.{0} (ModuleCat.{0} Rᵐᵒᵖ) := hasExt_of_enoughProjectives.{0} (ModuleCat.{0} Rᵐᵒᵖ)
      letI := (syzAt R M m).instAdd
      letI := (syzAt R M m).instMod
      Subsingleton (Ext.{0} (ModuleCat.of Rᵐᵒᵖ M) Y (m + 1)) ↔
        Subsingleton (Ext.{0} (ModuleCat.of Rᵐᵒᵖ (syzAt R M m).K) Y 1) := by
  intro m
  let _ : HasExt.{0} (ModuleCat.{0} Rᵐᵒᵖ) := hasExt_of_enoughProjectives.{0} (ModuleCat.{0} Rᵐᵒᵖ)
  have hstep : ∀ (i j : ℕ),
      letI := (syzAt R M i).instAdd
      letI := (syzAt R M i).instMod
      letI := (syzAt R M (i + 1)).instAdd
      letI := (syzAt R M (i + 1)).instMod
      Subsingleton (Ext.{0} (ModuleCat.of Rᵐᵒᵖ (syzAt R M i).K) Y (j + 2)) ↔
        Subsingleton (Ext.{0} (ModuleCat.of Rᵐᵒᵖ (syzAt R M (i + 1)).K) Y (j + 1)) := by
    intro i j
    letI := (syzAt R M i).instAdd
    letI := (syzAt R M i).instMod
    let S := (syzAt R M i).π.shortComplexKer
    have hS : S.ShortExact := LinearMap.shortExact_shortComplexKer (syzAt R M i).hπ
    have hP : Projective S.X₂ := ModuleCat.projective_of_categoryTheory_projective S.X₂
    constructor
    · intro hsub
      change Subsingleton (Ext.{0} S.X₁ Y (j + 1))
      refine subsingleton_of_forall_eq 0 fun x₁ => ?_
      have hx₁ : hS.extClass.comp x₁ (by omega : 1 + (j + 1) = j + 2) = 0 := Subsingleton.elim _ 0
      obtain ⟨x₂, hx₂⟩ := Ext.contravariant_sequence_exact₁ hS Y x₁ (by omega : 1 + (j + 1) = j + 2) hx₁
      have hx₂0 : x₂ = 0 := Ext.eq_zero_of_projective x₂
      rw [← hx₂, hx₂0, Ext.comp_zero]
    · intro hsub
      haveI : Subsingleton (Ext.{0} S.X₁ Y (j + 1)) := hsub
      change Subsingleton (Ext.{0} S.X₃ Y (j + 2))
      refine subsingleton_of_forall_eq 0 fun x₃ => ?_
      have hx₃ : (Ext.mk₀ S.g).comp x₃ (zero_add (j + 2)) = 0 := Ext.eq_zero_of_projective _
      obtain ⟨x₁, hx₁⟩ := Ext.contravariant_sequence_exact₃ hS Y x₃ hx₃ (by omega : 1 + (j + 1) = j + 2)
      have hx₁0 : x₁ = 0 := Subsingleton.elim x₁ 0
      rw [← hx₁, hx₁0, Ext.comp_zero]
  have hind : ∀ (k j : ℕ),
      letI := (syzAt R M k).instAdd
      letI := (syzAt R M k).instMod
      Subsingleton (Ext.{0} (ModuleCat.of Rᵐᵒᵖ M) Y (k + j + 1)) ↔
        Subsingleton (Ext.{0} (ModuleCat.of Rᵐᵒᵖ (syzAt R M k).K) Y (j + 1)) := by
    intro k
    induction k with
    | zero =>
      intro j
      simp only [zero_add]
      exact Iff.rfl
    | succ k ih =>
      intro j
      have h1 := ih (j + 1)
      have h2 := hstep k j
      have heq : k + (j + 1) + 1 = k + 1 + j + 1 := by omega
      rw [heq] at h1
      exact h1.trans h2
  exact hind m 0

private lemma subsingleton_ext_succ_iff_lift {R : Type} [Ring R] [IsNoetherianRing Rᵐᵒᵖ]
    (M : Type) [AddCommGroup M] [Module Rᵐᵒᵖ M] [Module.Finite Rᵐᵒᵖ M]
    (Y : ModuleCat.{0} Rᵐᵒᵖ) (m : ℕ) :
    letI : HasExt.{0} (ModuleCat.{0} Rᵐᵒᵖ) := hasExt_of_enoughProjectives.{0} (ModuleCat.{0} Rᵐᵒᵖ)
    Subsingleton (Ext.{0} (ModuleCat.of Rᵐᵒᵖ M) Y (m + 1)) ↔
      ∀ h : (Fin (syzAt R M (m + 1)).d → Rᵐᵒᵖ) →ₗ[Rᵐᵒᵖ] Y,
        h.comp (syzDiff R M (m + 1)) = 0 →
        ∃ f : (Fin (syzAt R M m).d → Rᵐᵒᵖ) →ₗ[Rᵐᵒᵖ] Y, h = f.comp (syzDiff R M m) := by
  let _ : HasExt.{0} (ModuleCat.{0} Rᵐᵒᵖ) := hasExt_of_enoughProjectives.{0} (ModuleCat.{0} Rᵐᵒᵖ)
  rw [subsingleton_ext_succ_iff_syz M Y m]
  letI := (syzAt R M m).instAdd
  letI := (syzAt R M m).instMod
  letI := (syzAt R M (m + 1)).instAdd
  letI := (syzAt R M (m + 1)).instMod
  let S := (syzAt R M m).π.shortComplexKer
  have hS : S.ShortExact := LinearMap.shortExact_shortComplexKer (syzAt R M m).hπ
  have hP : Projective S.X₂ := ModuleCat.projective_of_categoryTheory_projective S.X₂
  constructor
  · intro hsub h hh0
    have hker : LinearMap.ker (syzAt R M (m + 1)).π ≤ LinearMap.ker h := by
      intro v hv
      obtain ⟨w, hw⟩ := (syzAt R M (m + 2)).hπ ⟨v, hv⟩
      have hdw : syzDiff R M (m + 1) w = v := congrArg Subtype.val hw
      rw [LinearMap.mem_ker, ← hdw]
      exact LinearMap.congr_fun hh0 w
    let g : LinearMap.ker (syzAt R M m).π →ₗ[Rᵐᵒᵖ] Y :=
      ((LinearMap.ker (syzAt R M (m + 1)).π).liftQ h hker).comp
        (LinearMap.quotKerEquivOfSurjective (syzAt R M (m + 1)).π (syzAt R M (m + 1)).hπ).symm.toLinearMap
    have hg_comp : g.comp (syzAt R M (m + 1)).π = h := by
      apply LinearMap.ext; intro v
      change ((LinearMap.ker (syzAt R M (m + 1)).π).liftQ h hker)
        ((LinearMap.quotKerEquivOfSurjective (syzAt R M (m + 1)).π (syzAt R M (m + 1)).hπ).symm
          ((syzAt R M (m + 1)).π v)) = h v
      have hq : (LinearMap.quotKerEquivOfSurjective (syzAt R M (m + 1)).π (syzAt R M (m + 1)).hπ).symm
          ((syzAt R M (m + 1)).π v) = Submodule.Quotient.mk v := by
        apply (LinearMap.quotKerEquivOfSurjective (syzAt R M (m + 1)).π (syzAt R M (m + 1)).hπ).injective
        simp [LinearMap.quotKerEquivOfSurjective]
      rw [hq, Submodule.liftQ_apply]
    let x₁ : Ext.{0} S.X₁ Y 0 := Ext.mk₀ (ModuleCat.ofHom g)
    have hx₁ : hS.extClass.comp x₁ (add_zero 1) = 0 := Subsingleton.elim _ 0
    obtain ⟨x₂, hx₂⟩ := Ext.contravariant_sequence_exact₁ hS Y x₁ (add_zero 1) hx₁
    let f : (Fin (syzAt R M m).d → Rᵐᵒᵖ) →ₗ[Rᵐᵒᵖ] Y := (Ext.homEquiv₀ x₂).hom
    have hf_sub : f.comp (LinearMap.ker (syzAt R M m).π).subtype = g := by
      have hcomp : S.f ≫ Ext.homEquiv₀ x₂ = ModuleCat.ofHom g := by
        apply Ext.homEquiv₀.symm.injective
        have h1 : Ext.homEquiv₀.symm (S.f ≫ Ext.homEquiv₀ x₂) =
            (Ext.mk₀ S.f).comp (Ext.mk₀ (Ext.homEquiv₀ x₂)) (zero_add 0) := by
          rw [Ext.mk₀_comp_mk₀]; rfl
        rw [h1, Ext.mk₀_homEquiv₀_apply, hx₂]; rfl
      exact ModuleCat.hom_ext_iff.mp hcomp
    refine ⟨f, ?_⟩
    calc h = g.comp (syzAt R M (m + 1)).π := hg_comp.symm
      _ = (f.comp (LinearMap.ker (syzAt R M m).π).subtype).comp (syzAt R M (m + 1)).π := by rw [hf_sub]
      _ = f.comp (syzDiff R M m) := rfl
  · intro hlift
    refine subsingleton_of_forall_eq 0 fun x₃ => ?_
    have hx₃ : (Ext.mk₀ S.g).comp x₃ (zero_add 1) = 0 := Ext.eq_zero_of_projective _
    obtain ⟨x₁, hx₁⟩ := Ext.contravariant_sequence_exact₃ hS Y x₃ hx₃ (add_zero 1)
    let g : LinearMap.ker (syzAt R M m).π →ₗ[Rᵐᵒᵖ] Y := (Ext.homEquiv₀ x₁).hom
    let h : (Fin (syzAt R M (m + 1)).d → Rᵐᵒᵖ) →ₗ[Rᵐᵒᵖ] Y := g.comp (syzAt R M (m + 1)).π
    have hh0 : h.comp (syzDiff R M (m + 1)) = 0 := by
      apply LinearMap.ext; intro v
      change g ((syzAt R M (m + 1)).π ((syzAt R M (m + 2)).π v).1) = 0
      have h0 : (syzAt R M (m + 1)).π ((syzAt R M (m + 2)).π v).1 = 0 := ((syzAt R M (m + 2)).π v).2
      rw [h0]
      exact map_zero g
    obtain ⟨f, hf⟩ := hlift h hh0
    have hfg : f.comp (LinearMap.ker (syzAt R M m).π).subtype = g := by
      apply LinearMap.ext; intro y
      obtain ⟨v, rfl⟩ := (syzAt R M (m + 1)).hπ y
      exact (LinearMap.congr_fun hf v).symm
    have hcomp : S.f ≫ ModuleCat.ofHom f = Ext.homEquiv₀ x₁ := by
      apply ModuleCat.hom_ext; exact hfg
    have hx₁_eq : (Ext.mk₀ S.f).comp (Ext.mk₀ (ModuleCat.ofHom f)) (zero_add 0) = x₁ := by
      rw [Ext.mk₀_comp_mk₀, hcomp, Ext.mk₀_homEquiv₀_apply]
    rw [← hx₁, ← hx₁_eq, ← Ext.comp_assoc hS.extClass (Ext.mk₀ S.f) (Ext.mk₀ (ModuleCat.ofHom f))
      (add_zero 1) (zero_add 0) (add_zero 1), hS.extClass_comp, Ext.zero_comp]

private lemma ker_le_range_iff_subsingleton_ext {R : Type} [Ring R] [IsNoetherianRing Rᵐᵒᵖ]
    (M : Type) [AddCommGroup M] [Module Rᵐᵒᵖ M] [Module.Finite Rᵐᵒᵖ M]
    (X : Type) [AddCommGroup X] [Module R X] (m : ℕ) :
    letI : HasExt.{0} (ModuleCat.{0} Rᵐᵒᵖ) := hasExt_of_enoughProjectives.{0} (ModuleCat.{0} Rᵐᵒᵖ)
    (matApply (syzDiff R M m) X).ker ≤ (matApply (syzDiff R M (m + 1)) X).range ↔
      Subsingleton (Ext.{0} (ModuleCat.of Rᵐᵒᵖ M) (LeftCharDual.obj (ModuleCat.of R X)) (m + 1)) := by
  let _ : HasExt.{0} (ModuleCat.{0} Rᵐᵒᵖ) := hasExt_of_enoughProjectives.{0} (ModuleCat.{0} Rᵐᵒᵖ)
  rw [subsingleton_ext_succ_iff_lift M (LeftCharDual.obj (ModuleCat.of R X)) m]
  constructor
  · intro hle h hh0
    let h' : (Fin (syzAt R M (m + 1)).d → Rᵐᵒᵖ) →ₗ[Rᵐᵒᵖ] LeftCharDual R X := h
    let χ : CharacterModule (Fin (syzAt R M (m + 1)).d → X) := freeHomToChar h'
    have hχ_ker : ∀ w ∈ (matApply (syzDiff R M m) X).ker, χ w = 0 := by
      intro w hw
      obtain ⟨u, rfl⟩ := hle hw
      have hcomp := freeHomToChar_comp (syzDiff R M (m + 1)) h'
      have h0 : (freeHomToChar (h'.comp (syzDiff R M (m + 1)))) u = 0 := by
        have hh0' : h'.comp (syzDiff R M (m + 1)) = 0 := hh0
        rw [hh0']
        change ∑ i : Fin _, ((0 : _ →ₗ[Rᵐᵒᵖ] LeftCharDual R X) (Pi.single i 1)).toChar (u i) = 0
        exact Finset.sum_eq_zero fun i _ => rfl
      rw [hcomp] at h0
      exact h0
    let imA := (matApply (syzDiff R M m) X).range
    let ψ₀ : imA →+ AddCircle (1 : ℚ) :=
      { toFun := fun y => χ (Classical.choose y.2)
        map_zero' := by
          have hspec : matApply (syzDiff R M m) X (Classical.choose (imA.zero_mem)) = 0 :=
            Classical.choose_spec imA.zero_mem
          exact hχ_ker _ hspec
        map_add' := fun y₁ y₂ => by
          have h1 := Classical.choose_spec y₁.2
          have h2 := Classical.choose_spec y₂.2
          have h12 := Classical.choose_spec (imA.add_mem y₁.2 y₂.2)
          have hker : Classical.choose (imA.add_mem y₁.2 y₂.2) -
              (Classical.choose y₁.2 + Classical.choose y₂.2) ∈ (matApply (syzDiff R M m) X).ker := by
            rw [AddMonoidHom.mem_ker, map_sub, map_add, h1, h2, h12, sub_self]
          have h0 := hχ_ker _ hker
          rw [map_sub, map_add, sub_eq_zero] at h0
          exact h0 }
    obtain ⟨ψ, hψ⟩ := (Module.Baer.of_divisible (AddCircle (1 : ℚ))).extension_property_addMonoidHom
      imA.subtype imA.subtype_injective ψ₀
    refine ⟨charToFreeHom ψ, ?_⟩
    have hcomp := freeHomToChar_comp (syzDiff R M m) (charToFreeHom (R := R) ψ)
    rw [freeHomToChar_charToFreeHom (R := R) ψ] at hcomp
    have hchar_eq : freeHomToChar h' = ψ.comp (matApply (syzDiff R M m) X) := by
      apply AddMonoidHom.ext
      intro w
      have hmem : matApply (syzDiff R M m) X w ∈ imA := ⟨w, rfl⟩
      have hψw : ψ (matApply (syzDiff R M m) X w) = ψ₀ ⟨matApply (syzDiff R M m) X w, hmem⟩ :=
        congrArg (fun g : imA →+ AddCircle (1 : ℚ) => g ⟨matApply (syzDiff R M m) X w, hmem⟩) hψ
      rw [AddMonoidHom.comp_apply, hψw]
      have hspec : matApply (syzDiff R M m) X (Classical.choose hmem) = matApply (syzDiff R M m) X w :=
        Classical.choose_spec hmem
      have hdiff : w - Classical.choose hmem ∈ (matApply (syzDiff R M m) X).ker := by
        rw [AddMonoidHom.mem_ker, map_sub, hspec, sub_self]
      have h0 := hχ_ker _ hdiff
      rw [map_sub, sub_eq_zero] at h0
      exact h0
    change h' = (charToFreeHom (R := R) ψ).comp (syzDiff R M m)
    rw [← charToFreeHom_freeHomToChar h', hchar_eq, ← hcomp, charToFreeHom_freeHomToChar]
  · intro hlift w hw
    by_contra hnot
    let Q := (Fin (syzAt R M (m + 1)).d → X) ⧸ (matApply (syzDiff R M (m + 1)) X).range
    have hqne : (QuotientAddGroup.mk w : Q) ≠ 0 := by
      intro h0
      rw [QuotientAddGroup.eq_zero_iff] at h0
      exact hnot h0
    obtain ⟨ψ, hψ⟩ := CharacterModule.exists_character_apply_ne_zero_of_ne_zero hqne
    let χ : CharacterModule (Fin (syzAt R M (m + 1)).d → X) :=
      ψ.comp (QuotientAddGroup.mk' (matApply (syzDiff R M (m + 1)) X).range)
    let h := charToFreeHom (R := R) χ
    have hh0 : h.comp (syzDiff R M (m + 1)) = 0 := by
      rw [← charToFreeHom_freeHomToChar (h.comp (syzDiff R M (m + 1)))]
      have hcomp := freeHomToChar_comp (syzDiff R M (m + 1)) h
      change freeHomToChar (h.comp (syzDiff R M (m + 1))) =
        (freeHomToChar (charToFreeHom (R := R) χ)).comp (matApply (syzDiff R M (m + 1)) X) at hcomp
      rw [freeHomToChar_charToFreeHom (R := R) χ] at hcomp
      have hchar0 : χ.comp (matApply (syzDiff R M (m + 1)) X) = 0 := by
        apply AddMonoidHom.ext
        intro u
        change ψ (QuotientAddGroup.mk (matApply (syzDiff R M (m + 1)) X u)) = 0
        have h0 : (QuotientAddGroup.mk (matApply (syzDiff R M (m + 1)) X u) : Q) = 0 :=
          (QuotientAddGroup.eq_zero_iff _).mpr ⟨u, rfl⟩
        rw [h0, map_zero]
      rw [hcomp, hchar0]
      apply LinearMap.ext
      intro v
      refine LeftCharDual.ext fun x => ?_
      change ∑ i : Fin (syzAt R M (m + 2)).d,
        (0 : CharacterModule (Fin (syzAt R M (m + 2)).d → X))
          (Pi.single (M := fun _ => X) i ((v i).unop • x)) = 0
      exact Finset.sum_eq_zero fun i _ => rfl
    obtain ⟨f, hf⟩ := hlift h hh0
    let f' : (Fin (syzAt R M m).d → Rᵐᵒᵖ) →ₗ[Rᵐᵒᵖ] LeftCharDual R X := f
    have hcomp := freeHomToChar_comp (syzDiff R M m) f'
    have hf' : h = f'.comp (syzDiff R M m) := hf
    rw [← hf'] at hcomp
    change freeHomToChar (charToFreeHom (R := R) χ) = (freeHomToChar f').comp (matApply (syzDiff R M m) X) at hcomp
    rw [freeHomToChar_charToFreeHom (R := R) χ] at hcomp
    have hχw : χ w = 0 := by
      have hw0 : matApply (syzDiff R M m) X w = 0 := hw
      rw [hcomp]
      change (freeHomToChar f') (matApply (syzDiff R M m) X w) = 0
      rw [hw0]
      exact map_zero (freeHomToChar f')
    exact hψ hχw

/-- `matApply` over `(R ⧸ P)ᵐᵒᵖ` as an `(R ⧸ P)ᵐᵒᵖ`-linear map. -/
private def matApplyOp {R : Type} [Ring R] (P : Ideal R) [P.IsTwoSided] {p q : ℕ}
    (A : (Fin p → Rᵐᵒᵖ) →ₗ[Rᵐᵒᵖ] (Fin q → Rᵐᵒᵖ)) :
    (Fin p → (R ⧸ P)ᵐᵒᵖ) →ₗ[(R ⧸ P)ᵐᵒᵖ] (Fin q → (R ⧸ P)ᵐᵒᵖ) where
  toFun w j := ∑ i : Fin p,
    MulOpposite.op (Ideal.Quotient.mk P (A (Pi.single i (1 : Rᵐᵒᵖ)) j).unop * (w i).unop)
  map_add' w₁ w₂ := by
    ext j
    simp [MulOpposite.unop_add, mul_add, MulOpposite.op_add, Finset.sum_add_distrib]
  map_smul' s w := by
    ext j
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.sum_apply]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    apply MulOpposite.unop_injective
    simp [mul_assoc]

private lemma matApplyOp_eq_matApply {R : Type} [Ring R] (P : Ideal R) [P.IsTwoSided] {p q : ℕ}
    (A : (Fin p → Rᵐᵒᵖ) →ₗ[Rᵐᵒᵖ] (Fin q → Rᵐᵒᵖ)) (w : Fin p → (R ⧸ P)ᵐᵒᵖ) (j : Fin q) :
    (matApplyOp P A w j).unop =
      (matApply A (ResMod P (R ⧸ P)) (fun i => ⟨(w i).unop⟩) j).val := by
  have hunop : (∑ i : Fin p,
      MulOpposite.op (Ideal.Quotient.mk P (A (Pi.single i 1) j).unop * (w i).unop)).unop =
      ∑ i : Fin p, (MulOpposite.op (Ideal.Quotient.mk P (A (Pi.single i 1) j).unop * (w i).unop)).unop :=
    map_sum MulOpposite.opAddEquiv.symm _ _
  change (∑ i : Fin p,
    MulOpposite.op (Ideal.Quotient.mk P (A (Pi.single i 1) j).unop * (w i).unop)).unop = _
  rw [hunop]
  have hsum : ∀ (s : Finset (Fin p)) (g : Fin p → ResMod P (R ⧸ P)),
      (∑ i ∈ s, g i).val = ∑ i ∈ s, (g i).val := by
    intro s g
    classical
    induction s using Finset.induction_on with
    | empty => rfl
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact congrArg ((g a).val + ·) ih
  change _ = (∑ i : Fin p, (A (Pi.single i 1) j).unop • (⟨(w i).unop⟩ : ResMod P (R ⧸ P))).val
  rw [hsum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rfl

private lemma matApplyOp_comp_eq_zero {R : Type} [Ring R] [IsNoetherianRing Rᵐᵒᵖ]
    (P : Ideal R) [P.IsTwoSided]
    (M : Type) [AddCommGroup M] [Module Rᵐᵒᵖ M] [Module.Finite Rᵐᵒᵖ M] (m : ℕ)
    (v : Fin (syzAt R M (m + 2)).d → (R ⧸ P)ᵐᵒᵖ) :
    matApplyOp P (syzDiff R M m) (matApplyOp P (syzDiff R M (m + 1)) v) = 0 := by
  ext j
  apply MulOpposite.unop_injective
  rw [Pi.zero_apply, MulOpposite.unop_zero, matApplyOp_eq_matApply]
  have h1 : (fun i => (⟨(matApplyOp P (syzDiff R M (m + 1)) v i).unop⟩ : ResMod P (R ⧸ P))) =
      matApply (syzDiff R M (m + 1)) (ResMod P (R ⧸ P)) (fun i => ⟨(v i).unop⟩) := by
    ext i
    exact ResMod.ext (matApplyOp_eq_matApply P (syzDiff R M (m + 1)) v i)
  rw [h1]
  change ((matApply (syzDiff R M m) (ResMod P (R ⧸ P))).comp
    (matApply (syzDiff R M (m + 1)) (ResMod P (R ⧸ P))) (fun i => ⟨(v i).unop⟩) j).val = 0
  rw [← matApply_comp, syzDiff_comp_eq_zero, matApply_zero]
  rfl

/-- Killing `¬ HasProjectiveDimensionLE (ResMod P (R ⧸ P)) n` when every essential left ideal
`E` of the prime quotient `R ⧸ P` has `HasProjectiveDimensionLE (ResMod P ((R ⧸ P) ⧸ E)) n`. -/
private lemma hasProjectiveDimensionLE_prime_quot {R : Type} [Ring R]
    [IsNoetherianRing R] [IsNoetherianRing Rᵐᵒᵖ] (n : ℕ)
    (hsimp : ∀ (S : Type) [AddCommGroup S] [Module R S] [IsSimpleModule R S],
      projDim R (ModuleCat.of R S) ≤ (n : ℕ∞))
    (P : Ideal R) [P.IsTwoSided]
    (hprime : ∀ a b : R ⧸ P, (∀ x : R ⧸ P, a * x * b = 0) → a = 0 ∨ b = 0)
    (hess_pd : ∀ E : Submodule (R ⧸ P) (R ⧸ P),
      (∀ L : Submodule (R ⧸ P) (R ⧸ P), L ≠ ⊥ → E ⊓ L ≠ ⊥) →
      HasProjectiveDimensionLE (ModuleCat.of R (ResMod P ((R ⧸ P) ⧸ E))) n) :
    HasProjectiveDimensionLE (ModuleCat.of R (ResMod P (R ⧸ P))) n := by
  haveI : IsNoetherianRing (R ⧸ P) := isNoetherianRing_quot P
  haveI : IsNoetherianRing (R ⧸ P)ᵐᵒᵖ := isNoetherianRing_quot_op P
  haveI : Module.Finite R (ResMod P (R ⧸ P)) := ResMod.finite_of_finite
  by_contra hnotpd
  -- Step 1: R ⧸ P cannot be semisimple (otherwise finite length over R, so pd ≤ n).
  have hnotss : ¬ IsSemisimpleModule (R ⧸ P) (R ⧸ P) := by
    intro hss
    haveI : IsArtinian (R ⧸ P) (R ⧸ P) := inferInstance
    haveI : IsArtinian R (ResMod P (R ⧸ P)) := ResMod.isArtinian_of_isArtinian
    have hfl : IsFiniteLength R (ResMod P (R ⧸ P)) :=
      isFiniteLength_iff_isNoetherian_isArtinian.mpr ⟨inferInstance, inferInstance⟩
    exact hnotpd (hasProjectiveDimensionLE_of_isFiniteLength n hsimp hfl)
  -- Step 2: By LeftCharDual + Auslander on Rᵐᵒᵖ, find cyclic M = Rᵐᵒᵖ ⧸ J and k > n with Ext^k ≠ 0.
  have hnotid : ¬ HasInjectiveDimensionLE (LeftCharDual.obj (ModuleCat.of R (ResMod P (R ⧸ P)))) n := by
    intro hid
    exact hnotpd (LeftCharDual.hasProjectiveDimensionLE_of_hasInjectiveDimensionLE
      (ModuleCat.of R (ResMod P (R ⧸ P))) n)
  have hex_ext : ∃ (J : Submodule Rᵐᵒᵖ Rᵐᵒᵖ) (k : ℕ), n < k ∧
      letI : HasExt.{0} (ModuleCat.{0} Rᵐᵒᵖ) := hasExt_of_enoughProjectives.{0} (ModuleCat.{0} Rᵐᵒᵖ)
      ¬ Subsingleton (Ext.{0} (ModuleCat.of Rᵐᵒᵖ (Rᵐᵒᵖ ⧸ J))
        (LeftCharDual.obj (ModuleCat.of R (ResMod P (R ⧸ P)))) k) := by
    by_contra hall
    push Not at hall
    apply hnotid
    rw [HasInjectiveDimensionLE, hasInjectiveDimensionLT_iff]
    intro k hk X e
    have hsub := subsingleton_ext_of_cyclic Rᵐᵒᵖ n
      (LeftCharDual.obj (ModuleCat.of R (ResMod P (R ⧸ P)))) hall X k hk
    exact Subsingleton.elim e 0
  obtain ⟨J, k, hnk, hnot_sub⟩ := hex_ext
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  -- Step 3: Form the finitely generated right (R ⧸ P)-module T = ker(d_m) / im(d_{m+1}).
  let M := Rᵐᵒᵖ ⧸ J
  let dm := matApplyOp P (syzDiff R M m)
  let dm1 := matApplyOp P (syzDiff R M (m + 1))
  let dm2 := matApplyOp P (syzDiff R M (m + 2))
  let Zsub : Submodule (R ⧸ P)ᵐᵒᵖ (Fin (syzAt R M (m + 1)).d → (R ⧸ P)ᵐᵒᵖ) := LinearMap.ker dm
  let Bsub : Submodule (R ⧸ P)ᵐᵒᵖ Zsub := Submodule.comap Zsub.subtype (LinearMap.range dm1)
  let T := Zsub ⧸ Bsub
  haveI : Module.Finite (R ⧸ P)ᵐᵒᵖ T := inferInstance
  -- Step 4: T is nontrivial (since ker(dm) ⊄ range(dm1) by ker_le_range_iff_subsingleton_ext).
  have hT_nt : Nontrivial T := by
    have hnotle : ¬ (matApply (syzDiff R M m) (ResMod P (R ⧸ P))).ker ≤
        (matApply (syzDiff R M (m + 1)) (ResMod P (R ⧸ P))).range := by
      intro hle
      exact hnot_sub ((ker_le_range_iff_subsingleton_ext M (ResMod P (R ⧸ P)) m).mp hle)
    rw [SetLike.not_le_iff_exists] at hnotle
    obtain ⟨w, hwker, hwnot⟩ := hnotle
    let w_op : Fin (syzAt R M (m + 1)).d → (R ⧸ P)ᵐᵒᵖ := fun i => MulOpposite.op (w i).val
    have hw_op_ker : w_op ∈ Zsub := by
      rw [LinearMap.mem_ker]
      ext j
      apply MulOpposite.unop_injective
      rw [Pi.zero_apply, MulOpposite.unop_zero, matApplyOp_eq_matApply]
      have hw0 : matApply (syzDiff R M m) (ResMod P (R ⧸ P)) w = 0 := hwker
      exact congrArg (fun f => (f j).val) hw0
    refine ⟨Submodule.Quotient.mk ⟨w_op, hw_op_ker⟩, 0, fun h0 => ?_⟩
    rw [Submodule.Quotient.mk_eq_zero] at h0
    obtain ⟨u_op, hu_eq⟩ := h0
    apply hwnot
    refine ⟨fun i => ⟨(u_op i).unop⟩, ?_⟩
    ext j
    apply ResMod.ext
    change (matApply (syzDiff R M (m + 1)) (ResMod P (R ⧸ P)) (fun i => ⟨(u_op i).unop⟩) j).val = (w j).val
    rw [← matApplyOp_eq_matApply, hu_eq]
    rfl
  -- Step 5: Right multiplication by any right-regular c ∈ R ⧸ P is bijective on T.
  have hdiv : ∀ c : R ⧸ P, (∀ x : R ⧸ P, x * c = 0 → x = 0) →
      Function.Bijective (fun t : T => MulOpposite.op c • t) := by
    intro c hc_reg
    let Ec : Submodule (R ⧸ P) (R ⧸ P) := Submodule.span (R ⧸ P) ({c} : Set (R ⧸ P))
    have hEc_ess : ∀ L : Submodule (R ⧸ P) (R ⧸ P), L ≠ ⊥ → Ec ⊓ L ≠ ⊥ :=
      right_regular_span_essential hc_reg
    have hpd_c : HasProjectiveDimensionLE (ModuleCat.of R (ResMod P ((R ⧸ P) ⧸ Ec))) n :=
      hess_pd Ec hEc_ess
    have hid_c : HasInjectiveDimensionLE
        (LeftCharDual.obj (ModuleCat.of R (ResMod P ((R ⧸ P) ⧸ Ec)))) n :=
      LeftCharDual.hasInjectiveDimensionLE_of_hasProjectiveDimensionLE _ n
    have hex_m : (matApply (syzDiff R M m) (ResMod P ((R ⧸ P) ⧸ Ec))).ker ≤
        (matApply (syzDiff R M (m + 1)) (ResMod P ((R ⧸ P) ⧸ Ec))).range := by
      rw [ker_le_range_iff_subsingleton_ext]
      let _ : HasExt.{0} (ModuleCat.{0} Rᵐᵒᵖ) := hasExt_of_enoughProjectives.{0} (ModuleCat.{0} Rᵐᵒᵖ)
      exact HasInjectiveDimensionLT.subsingleton _ (n + 1) (m + 1) hnk _
    have hex_m1 : (matApply (syzDiff R M (m + 1)) (ResMod P ((R ⧸ P) ⧸ Ec))).ker ≤
        (matApply (syzDiff R M (m + 2)) (ResMod P ((R ⧸ P) ⧸ Ec))).range := by
      rw [ker_le_range_iff_subsingleton_ext]
      let _ : HasExt.{0} (ModuleCat.{0} Rᵐᵒᵖ) := hasExt_of_enoughProjectives.{0} (ModuleCat.{0} Rᵐᵒᵖ)
      exact HasInjectiveDimensionLT.subsingleton _ (n + 1) (m + 2) (by omega) _
    let qMap : ResMod P (R ⧸ P) →ₗ[R] ResMod P ((R ⧸ P) ⧸ Ec) := ResMod.map Ec.mkQ
    have hq_ker : ∀ x : R ⧸ P, qMap ⟨x⟩ = 0 → ∃ y : R ⧸ P, y * c = x := by
      intro x hx
      have h0 : Ec.mkQ x = 0 := congrArg ResMod.val hx
      have hmem : x ∈ Ec := (Submodule.Quotient.mk_eq_zero Ec).mp h0
      exact Submodule.mem_span_singleton.mp hmem
    have hq_vec_ker : ∀ {p : ℕ} (v : Fin p → (R ⧸ P)ᵐᵒᵖ),
        (fun i => qMap ⟨(v i).unop⟩) = 0 → ∃ u : Fin p → (R ⧸ P)ᵐᵒᵖ, MulOpposite.op c • u = v := by
      intro p v hv
      have hcoord : ∀ i : Fin p, ∃ y : R ⧸ P, y * c = (v i).unop := fun i =>
        hq_ker (v i).unop (congrFun hv i)
      refine ⟨fun i => MulOpposite.op (Classical.choose (hcoord i)), ?_⟩
      ext i
      apply MulOpposite.unop_injective
      change Classical.choose (hcoord i) * c = (v i).unop
      exact Classical.choose_spec (hcoord i)
    have hmul_c_inj : ∀ {p : ℕ} (u₁ u₂ : Fin p → (R ⧸ P)ᵐᵒᵖ),
        MulOpposite.op c • u₁ = MulOpposite.op c • u₂ → u₁ = u₂ := by
      intro p u₁ u₂ h
      ext i
      apply MulOpposite.unop_injective
      have h1 : ((u₁ i).unop - (u₂ i).unop) * c = 0 := by
        rw [sub_mul, sub_eq_zero]
        exact congrArg MulOpposite.unop (congrFun h i)
      exact sub_eq_zero.mp (hc_reg _ h1)
    constructor
    · -- Injectivity of (op c • ·) on T
      intro t₁ t₂ ht
      induction t₁ using Submodule.Quotient.induction_on with
      | H z₁ =>
        induction t₂ using Submodule.Quotient.induction_on with
        | H z₂ =>
          have hsub0 : MulOpposite.op c • Submodule.Quotient.mk (p := Bsub) (z₁ - z₂) = 0 := by
            rw [Submodule.Quotient.mk_sub, smul_sub, sub_eq_zero]; exact ht
          rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at hsub0
          obtain ⟨w, hw⟩ := hsub0
          -- hw : dm1 w = op c • (z₁ - z₂).1
          have hqw_ker : (fun i => qMap ⟨(w i).unop⟩) ∈
              (matApply (syzDiff R M (m + 1)) (ResMod P ((R ⧸ P) ⧸ Ec))).ker := by
            rw [AddMonoidHom.mem_ker]
            ext j
            rw [matApply_natural (syzDiff R M (m + 1)) qMap (fun i => ⟨(w i).unop⟩) j]
            have hval : matApply (syzDiff R M (m + 1)) (ResMod P (R ⧸ P)) (fun i => ⟨(w i).unop⟩) j =
                ⟨(dm1 w j).unop⟩ :=
              ResMod.ext (matApplyOp_eq_matApply P (syzDiff R M (m + 1)) w j).symm
            rw [hval, hw]
            apply ResMod.ext
            change Ec.mkQ (((z₁ - z₂).1 j).unop * c) = 0
            change Submodule.Quotient.mk (p := Ec) (((z₁ - z₂).1 j).unop * c) = 0
            rw [Submodule.Quotient.mk_eq_zero]
            exact Submodule.mem_span_singleton.mpr ⟨((z₁ - z₂).1 j).unop, rfl⟩
          obtain ⟨u, hu⟩ := hex_m1 hqw_ker
          let u_op : Fin (syzAt R M (m + 3)).d → (R ⧸ P)ᵐᵒᵖ := fun i =>
            MulOpposite.op (Classical.choose (Submodule.mkQ_surjective Ec (u i).val))
          have hu_lift : (fun i => qMap ⟨(u_op i).unop⟩) = u := by
            ext i
            exact ResMod.ext (Classical.choose_spec (Submodule.mkQ_surjective Ec (u i).val))
          have hdiff_q : (fun i => qMap ⟨((w - dm2 u_op) i).unop⟩) = 0 := by
            ext i
            rw [Pi.zero_apply]
            have h1 : (⟨((w - dm2 u_op) i).unop⟩ : ResMod P (R ⧸ P)) =
                ⟨(w i).unop⟩ - ⟨(dm2 u_op i).unop⟩ := by
              apply ResMod.ext
              change (w i - dm2 u_op i).unop = (w i).unop + -(dm2 u_op i).unop
              rw [← sub_eq_add_neg]
              exact MulOpposite.unop_sub (w i) (dm2 u_op i)
            rw [h1, map_sub, sub_eq_zero]
            have h2 : qMap ⟨(dm2 u_op i).unop⟩ =
                matApply (syzDiff R M (m + 2)) (ResMod P ((R ⧸ P) ⧸ Ec)) u i := by
              rw [← hu_lift, matApply_natural (syzDiff R M (m + 2)) qMap (fun k => ⟨(u_op k).unop⟩) i]
              congr 1
              exact ResMod.ext (matApplyOp_eq_matApply P (syzDiff R M (m + 2)) u_op i)
            rw [h2, hu]
          obtain ⟨v, hv⟩ := hq_vec_ker (w - dm2 u_op) hdiff_q
          have hdm1_v : MulOpposite.op c • dm1 v = MulOpposite.op c • (z₁ - z₂).1 := by
            rw [← map_smul, hv, map_sub, hw]
            have h0 : dm1 (dm2 u_op) = 0 := matApplyOp_comp_eq_zero P M (m + 1) u_op
            rw [h0, sub_zero]
            rfl
          have hmem : z₁ - z₂ ∈ Bsub := ⟨v, hmul_c_inj (dm1 v) (z₁ - z₂).1 hdm1_v⟩
          exact sub_eq_zero.mp ((Submodule.Quotient.mk_eq_zero Bsub).mpr hmem)
    · -- Surjectivity of (op c • ·) on T
      intro t
      induction t using Submodule.Quotient.induction_on with
      | H z =>
        have hqz_ker : (fun i => qMap ⟨(z.1 i).unop⟩) ∈
            (matApply (syzDiff R M m) (ResMod P ((R ⧸ P) ⧸ Ec))).ker := by
          rw [AddMonoidHom.mem_ker]
          ext j
          rw [matApply_natural (syzDiff R M m) qMap (fun i => ⟨(z.1 i).unop⟩) j]
          have hval : matApply (syzDiff R M m) (ResMod P (R ⧸ P)) (fun i => ⟨(z.1 i).unop⟩) j =
              ⟨(dm z.1 j).unop⟩ :=
            ResMod.ext (matApplyOp_eq_matApply P (syzDiff R M m) z.1 j).symm
          rw [hval]
          have hz0 : dm z.1 = 0 := z.2
          rw [hz0, Pi.zero_apply, MulOpposite.unop_zero]
          exact map_zero qMap
        obtain ⟨u, hu⟩ := hex_m hqz_ker
        let u_op : Fin (syzAt R M (m + 2)).d → (R ⧸ P)ᵐᵒᵖ := fun i =>
          MulOpposite.op (Classical.choose (Submodule.mkQ_surjective Ec (u i).val))
        have hu_lift : (fun i => qMap ⟨(u_op i).unop⟩) = u := by
          ext i
          exact ResMod.ext (Classical.choose_spec (Submodule.mkQ_surjective Ec (u i).val))
        have hdiff_q : (fun i => qMap ⟨((z.1 - dm1 u_op) i).unop⟩) = 0 := by
          ext i
          rw [Pi.zero_apply]
          have h1 : (⟨((z.1 - dm1 u_op) i).unop⟩ : ResMod P (R ⧸ P)) =
              ⟨(z.1 i).unop⟩ - ⟨(dm1 u_op i).unop⟩ := by
            apply ResMod.ext
            change (z.1 i - dm1 u_op i).unop = (z.1 i).unop + -(dm1 u_op i).unop
            rw [← sub_eq_add_neg]
            exact MulOpposite.unop_sub (z.1 i) (dm1 u_op i)
          rw [h1, map_sub, sub_eq_zero]
          have h2 : qMap ⟨(dm1 u_op i).unop⟩ =
              matApply (syzDiff R M (m + 1)) (ResMod P ((R ⧸ P) ⧸ Ec)) u i := by
            rw [← hu_lift, matApply_natural (syzDiff R M (m + 1)) qMap (fun k => ⟨(u_op k).unop⟩) i]
            congr 1
            exact ResMod.ext (matApplyOp_eq_matApply P (syzDiff R M (m + 1)) u_op i)
          rw [h2, hu]
        obtain ⟨y, hy⟩ := hq_vec_ker (z.1 - dm1 u_op) hdiff_q
        have hy_ker : y ∈ Zsub := by
          rw [LinearMap.mem_ker]
          apply hmul_c_inj (dm y) 0
          rw [smul_zero, ← map_smul, hy, map_sub]
          have hz0 : dm z.1 = 0 := z.2
          have h0 : dm (dm1 u_op) = 0 := matApplyOp_comp_eq_zero P M m u_op
          rw [hz0, h0, sub_zero]
        refine ⟨Submodule.Quotient.mk ⟨y, hy_ker⟩, ?_⟩
        dsimp only
        rw [← Submodule.Quotient.mk_smul]
        apply (Submodule.Quotient.eq Bsub).mpr
        refine ⟨-u_op, ?_⟩
        rw [map_neg]
        change -(dm1 u_op) = MulOpposite.op c • y - z.1
        rw [hy]
        abel
  exact no_nonzero_fg_divisible_right_module hprime hnotss hdiv

end FreeResolutionHomology

section PrimeFactorEngine

private lemma hasProjectiveDimensionLE_of_torsion_fg {R : Type} [Ring R]
    [IsNoetherianRing R] [IsNoetherianRing Rᵐᵒᵖ] (n : ℕ)
    (P : Ideal R) [P.IsTwoSided]
    (hess_pd : ∀ E : Submodule (R ⧸ P) (R ⧸ P),
      (∀ L : Submodule (R ⧸ P) (R ⧸ P), L ≠ ⊥ → E ⊓ L ≠ ⊥) →
      HasProjectiveDimensionLE (ModuleCat.of R (ResMod P ((R ⧸ P) ⧸ E))) n)
    {X : Type} [AddCommGroup X] [Module (R ⧸ P) X] [hXfin : Module.Finite (R ⧸ P) X]
    (htor : ∀ x : X, ∀ L : Submodule (R ⧸ P) (R ⧸ P), L ≠ ⊥ →
      Submodule.comap (LinearMap.toSpanSingleton (R ⧸ P) X x) ⊥ ⊓ L ≠ ⊥) :
    HasProjectiveDimensionLE (ModuleCat.of R (ResMod P X)) n := by
  classical
  have hind : ∀ (s : Finset X),
      HasProjectiveDimensionLE (ModuleCat.of R (ResMod P ↥(Submodule.span (R ⧸ P) (s : Set X)))) n := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      have hsub : Subsingleton (ResMod P ↥(Submodule.span (R ⧸ P) ((∅ : Finset X) : Set X))) := by
        refine ⟨fun a b => ResMod.ext (Subtype.ext ?_)⟩
        have ha : a.val.1 ∈ (⊥ : Submodule (R ⧸ P) X) := by simpa using a.val.2
        have hb : b.val.1 ∈ (⊥ : Submodule (R ⧸ P) X) := by simpa using b.val.2
        rw [(Submodule.mem_bot _).mp ha, (Submodule.mem_bot _).mp hb]
      have : Projective (ModuleCat.of R (ResMod P ↥(Submodule.span (R ⧸ P) ((∅ : Finset X) : Set X)))) :=
        ⟨fun f _ _ => ⟨0, by ext x; rw [Subsingleton.elim x 0]; simp⟩⟩
      exact hasProjectiveDimensionLT_of_ge _ 1 (n + 1) (Nat.succ_le_succ (Nat.zero_le n))
    | @insert x s _ ih =>
      let U : Submodule (R ⧸ P) X := Submodule.span (R ⧸ P) (s : Set X)
      let V : Submodule (R ⧸ P) X := Submodule.span (R ⧸ P) ((insert x s : Finset X) : Set X)
      have hUV : U ≤ V := Submodule.span_mono (Finset.coe_subset.mpr (Finset.subset_insert x s))
      let U' : Submodule (R ⧸ P) V := Submodule.comap V.subtype U
      have hU'equiv : ResMod P U' ≃ₗ[R] ResMod P U :=
        { toFun := fun a => ⟨⟨a.val.1.1, a.val.2⟩⟩
          invFun := fun b => ⟨⟨⟨b.val.1, hUV b.val.2⟩, b.val.2⟩⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      have hpdU' : HasProjectiveDimensionLE (ModuleCat.of R (ResMod P U')) n :=
        hasProjectiveDimensionLE_of_linearEquiv hU'equiv n
      -- V ⧸ U' is cyclic generated by ⟨x, _⟩, hence isomorphic to (R ⧸ P) ⧸ E for an essential E.
      have hxV : x ∈ V := Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_insert_self x s))
      let φ : (R ⧸ P) →ₗ[R ⧸ P] (V ⧸ U') :=
        U'.mkQ.comp (LinearMap.toSpanSingleton (R ⧸ P) V ⟨x, hxV⟩)
      have hφ_surj : Function.Surjective φ := by
        intro q
        induction q using Submodule.Quotient.induction_on with
        | H v =>
          have hv : v.1 ∈ Submodule.span (R ⧸ P) (insert x (s : Set X)) := by simpa [V] using v.2
          rw [Submodule.mem_span_insert] at hv
          obtain ⟨r, y, hyU, hxy⟩ := hv
          refine ⟨r, ?_⟩
          apply (Submodule.Quotient.eq U').mpr
          change (r • (⟨x, hxV⟩ : V) - v).1 ∈ U
          have h1 : r • x - v.1 = -y := by
            rw [hxy]; abel
          change r • x - v.1 ∈ U
          rw [h1]
          exact U.neg_mem hyU
      let E : Submodule (R ⧸ P) (R ⧸ P) := LinearMap.ker φ
      have hE_ess : ∀ L : Submodule (R ⧸ P) (R ⧸ P), L ≠ ⊥ → E ⊓ L ≠ ⊥ := by
        intro L hL
        have hle : Submodule.comap (LinearMap.toSpanSingleton (R ⧸ P) X x) ⊥ ≤ E := by
          intro r hr
          rw [LinearMap.mem_ker]
          change Submodule.Quotient.mk (p := U') (r • ⟨x, hxV⟩) = 0
          rw [Submodule.Quotient.mk_eq_zero]
          change r • x ∈ U
          have h0 : r • x = 0 := hr
          rw [h0]
          exact U.zero_mem
        intro hbot
        apply htor x L hL
        rw [eq_bot_iff, ← hbot]
        exact inf_le_inf_right L hle
      have hpdQ_base : HasProjectiveDimensionLE (ModuleCat.of R (ResMod P ((R ⧸ P) ⧸ E))) n :=
        hess_pd E hE_ess
      let eQ : ResMod P (V ⧸ U') ≃ₗ[R] ResMod P ((R ⧸ P) ⧸ E) :=
        { toFun := fun a => ⟨(LinearMap.quotKerEquivOfSurjective φ hφ_surj).symm a.val⟩
          invFun := fun b => ⟨LinearMap.quotKerEquivOfSurjective φ hφ_surj b.val⟩
          left_inv := fun a => ResMod.ext ((LinearMap.quotKerEquivOfSurjective φ hφ_surj).apply_symm_apply a.val)
          right_inv := fun b => ResMod.ext ((LinearMap.quotKerEquivOfSurjective φ hφ_surj).symm_apply_apply b.val)
          map_add' := fun a b => ResMod.ext (map_add _ a.val b.val)
          map_smul' := fun r a => ResMod.ext (map_smul _ (Ideal.Quotient.mk P r) a.val) }
      have hpdQ : HasProjectiveDimensionLE (ModuleCat.of R (ResMod P (V ⧸ U'))) n :=
        hasProjectiveDimensionLE_of_linearEquiv eQ n
      have hSE := ResMod.shortExact_submodule (P := P) U'
      exact hSE.hasProjectiveDimensionLT_X₂ (n + 1) hpdU' hpdQ
  obtain ⟨s, hs⟩ := hXfin.fg_top
  haveI := hind s
  let eTop : ResMod P X ≃ₗ[R] ResMod P ↥(Submodule.span (R ⧸ P) (s : Set X)) :=
    { toFun := fun a => ⟨⟨a.val, hs.symm ▸ Submodule.mem_top⟩⟩
      invFun := fun b => ⟨b.val.1⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact hasProjectiveDimensionLE_of_linearEquiv eTop n

/-- From `HasProjectiveDimensionLE (ResMod P (R ⧸ P)) n` and `hess_pd` for all essential left
ideals of prime Noetherian `R ⧸ P`, deduce `HasProjectiveDimensionLE (ResMod P M) n` for every
finitely generated `(R ⧸ P)`-module `M`. -/
private lemma hasProjectiveDimensionLE_of_fg_over_prime {R : Type} [Ring R]
    [IsNoetherianRing R] [IsNoetherianRing Rᵐᵒᵖ] (n : ℕ)
    (P : Ideal R) [P.IsTwoSided]
    (hprime : ∀ a b : R ⧸ P, (∀ x : R ⧸ P, a * x * b = 0) → a = 0 ∨ b = 0)
    (hess_pd : ∀ E : Submodule (R ⧸ P) (R ⧸ P),
      (∀ L : Submodule (R ⧸ P) (R ⧸ P), L ≠ ⊥ → E ⊓ L ≠ ⊥) →
      HasProjectiveDimensionLE (ModuleCat.of R (ResMod P ((R ⧸ P) ⧸ E))) n)
    (hpdRbar : HasProjectiveDimensionLE (ModuleCat.of R (ResMod P (R ⧸ P))) n)
    {M : Type} [AddCommGroup M] [Module (R ⧸ P) M] [Module.Finite (R ⧸ P) M] :
    HasProjectiveDimensionLE (ModuleCat.of R (ResMod P M)) n := by
  haveI : IsNoetherianRing (R ⧸ P) := isNoetherianRing_quot P
  haveI : IsNoetherianRing (R ⧸ P)ᵐᵒᵖ := isNoetherianRing_quot_op P
  have hsp : ∀ a : R ⧸ P, (∀ x : R ⧸ P, a * x * a = 0) → a = 0 := fun a ha =>
    (hprime a a ha).elim id id
  -- First, every left ideal L of R ⧸ P has pd_R(ResMod P L) ≤ n.
  have hpd_leftIdeal : ∀ L : Submodule (R ⧸ P) (R ⧸ P),
      HasProjectiveDimensionLE (ModuleCat.of R (ResMod P L)) n := by
    intro L
    obtain ⟨K, hdisj, hess⟩ := exists_essential_disjoint L
    have hpdQ : HasProjectiveDimensionLE (ModuleCat.of R (ResMod P ((R ⧸ P) ⧸ (L ⊔ K)))) n :=
      hess_pd (L ⊔ K) hess
    have hSE := ResMod.shortExact_submodule (P := P) (L ⊔ K)
    have hpdLK : HasProjectiveDimensionLE (ModuleCat.of R (ResMod P ↥(L ⊔ K))) n :=
      hasProjectiveDimensionLE_X₁_of_shortExact hSE n hpdRbar hpdQ
    let eProd : (L × K) ≃ₗ[R ⧸ P] ↥(L ⊔ K) :=
      LinearEquiv.ofBijective
        (LinearMap.coprod (Submodule.inclusion (le_sup_left : L ≤ L ⊔ K))
          (Submodule.inclusion (le_sup_right : K ≤ L ⊔ K)))
        ⟨fun ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ h => by
          have hval : x₁.1 - x₂.1 = y₂.1 - y₁.1 := by
            have h1 : x₁.1 + y₁.1 = x₂.1 + y₂.1 := congrArg Subtype.val h
            apply eq_of_sub_eq_zero
            calc (x₁.1 - x₂.1) - (y₂.1 - y₁.1) = (x₁.1 + y₁.1) - (x₂.1 + y₂.1) := by abel
              _ = 0 := sub_eq_zero.mpr h1
          have hmem : x₁.1 - x₂.1 ∈ L ⊓ K :=
            ⟨L.sub_mem x₁.2 x₂.2, hval ▸ K.sub_mem y₂.2 y₁.2⟩
          rw [hdisj, Submodule.mem_bot] at hmem
          exact Prod.ext (Subtype.ext (sub_eq_zero.mp hmem))
            (Subtype.ext (sub_eq_zero.mp (hval.symm.trans hmem)).symm),
        fun ⟨z, hz⟩ => by
          obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.mp hz
          exact ⟨(⟨x, hx⟩, ⟨y, hy⟩), rfl⟩⟩
    let ι : ModuleCat.of R (ResMod P L) ⟶ ModuleCat.of R (ResMod P ↥(L ⊔ K)) :=
      ModuleCat.ofHom (ResMod.map (Submodule.inclusion (le_sup_left : L ≤ L ⊔ K)))
    let ρ : ModuleCat.of R (ResMod P ↥(L ⊔ K)) ⟶ ModuleCat.of R (ResMod P L) :=
      ModuleCat.ofHom (ResMod.map ((LinearMap.fst (R ⧸ P) L K).comp eProd.symm.toLinearMap))
    have hret : ι ≫ ρ = 𝟙 _ := by
      apply ModuleCat.hom_ext; apply LinearMap.ext; intro x
      apply ResMod.ext
      change (eProd.symm (Submodule.inclusion (le_sup_left : L ≤ L ⊔ K) x.val)).1 = x.val
      have hι : Submodule.inclusion (le_sup_left : L ≤ L ⊔ K) x.val = eProd (x.val, 0) :=
        Subtype.ext (by change x.val.1 = x.val.1 + 0; rw [add_zero])
      rw [hι, eProd.symm_apply_apply]
    exact hasProjectiveDimensionLE_of_retract ι ρ hret n
  -- Step 1: Torsion submodule T of M.
  let T : Submodule (R ⧸ P) M :=
    { carrier := {x : M | ∀ L : Submodule (R ⧸ P) (R ⧸ P), L ≠ ⊥ →
        Submodule.comap (LinearMap.toSpanSingleton (R ⧸ P) M x) ⊥ ⊓ L ≠ ⊥}
      add_mem' := fun {x y} hx hy L hL => by
        have hinf := isEssential_inf hx hy L hL
        intro hbot
        apply hinf
        rw [eq_bot_iff, ← hbot]
        refine inf_le_inf_right L fun r ⟨hrx, hry⟩ => ?_
        change r • (x + y) = 0
        have hx0 : r • x = 0 := hrx
        have hy0 : r • y = 0 := hry
        rw [smul_add, hx0, hy0, add_zero]
      zero_mem' := fun L hL => by
        have htop : Submodule.comap (LinearMap.toSpanSingleton (R ⧸ P) M (0 : M)) ⊥ = ⊤ := by
          ext r; simp
        rw [htop, top_inf_eq]
        exact hL
      smul_mem' := fun a {x} hx L hL => by
        have hcom := isEssential_comap_mulRight hx a L hL
        intro hbot
        apply hcom
        rw [eq_bot_iff, ← hbot]
        refine inf_le_inf_right L fun r hr => ?_
        change r • (a • x) = 0
        rw [← mul_smul]
        exact hr }
  haveI : Module.Finite (R ⧸ P) T := inferInstance
  have hpdT : HasProjectiveDimensionLE (ModuleCat.of R (ResMod P T)) n := by
    refine hasProjectiveDimensionLE_of_torsion_fg n P hess_pd fun ⟨x, hxT⟩ L hL => ?_
    have h1 := hxT L hL
    intro hbot
    apply h1
    rw [eq_bot_iff, ← hbot]
    refine inf_le_inf_right L fun r hr => ?_
    change r • (⟨x, hxT⟩ : T) = 0
    exact Subtype.ext hr
  -- Step 2: M' := M ⧸ T is torsion-free.
  let M' := M ⧸ T
  have hM'_tf : ∀ y : M', y ≠ 0 → ¬ ∀ L : Submodule (R ⧸ P) (R ⧸ P), L ≠ ⊥ →
      Submodule.comap (LinearMap.toSpanSingleton (R ⧸ P) M' y) ⊥ ⊓ L ≠ ⊥ := by
    intro y hy0 hess
    induction y using Submodule.Quotient.induction_on with
    | H x =>
      have hxT : x ∈ T := by
        intro L hL
        have hne := hess L hL
        rw [Submodule.ne_bot_iff] at hne
        obtain ⟨r, ⟨hr_tor, hrL⟩, hr0⟩ := hne
        have hrxT : r • x ∈ T := by
          have h0 : r • (Submodule.Quotient.mk x : M') = 0 := hr_tor
          rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at h0
          exact h0
        let F : Submodule (R ⧸ P) (R ⧸ P) :=
          Submodule.comap (LinearMap.toSpanSingleton (R ⧸ P) M (r • x)) ⊥
        obtain ⟨c, hcF, hc_reg⟩ := exists_right_regular_of_essential hsp F hrxT
        have hc_left := left_regular_of_right_regular hsp hc_reg
        rw [Submodule.ne_bot_iff]
        refine ⟨c * r, ⟨?_, L.smul_mem c hrL⟩, fun hcr => hr0 (hc_left r hcr)⟩
        change (c * r) • x = 0
        rw [mul_smul]
        exact hcF
      exact hy0 ((Submodule.Quotient.mk_eq_zero T).mpr hxT)
  -- Step 3: Pick a maximal submodule N ≤ M' with pd_R(ResMod P N) ≤ n.
  let S_pd : Set (Submodule (R ⧸ P) M') :=
    {N : Submodule (R ⧸ P) M' | HasProjectiveDimensionLE (ModuleCat.of R (ResMod P N)) n}
  have hS_ne : S_pd.Nonempty := by
    refine ⟨⊥, ?_⟩
    have hsub : Subsingleton (ResMod P (⊥ : Submodule (R ⧸ P) M')) :=
      ⟨fun a b => ResMod.ext (Subtype.ext (by
        rw [(Submodule.mem_bot _).mp a.val.2, (Submodule.mem_bot _).mp b.val.2]))⟩
    have : Projective (ModuleCat.of R (ResMod P (⊥ : Submodule (R ⧸ P) M'))) :=
      ⟨fun f _ _ => ⟨0, by ext x; rw [Subsingleton.elim x 0]; simp⟩⟩
    exact hasProjectiveDimensionLT_of_ge _ 1 (n + 1) (Nat.succ_le_succ (Nat.zero_le n))
  haveI : IsNoetherian (R ⧸ P) M' := inferInstance
  obtain ⟨N, hNpd, hNmax⟩ :=
    set_has_maximal_iff_noetherian.mpr (inferInstance : IsNoetherian (R ⧸ P) M') S_pd hS_ne
  -- Step 4: Show N is essential in M'.
  have hN_ess : ∀ W : Submodule (R ⧸ P) M', W ≠ ⊥ → N ⊓ W ≠ ⊥ := by
    intro W hW hdisj
    rw [Submodule.ne_bot_iff] at hW
    obtain ⟨w, hwW, hw0⟩ := hW
    have hnot := hM'_tf w hw0
    push Not at hnot
    obtain ⟨L, hLne, hLdisj⟩ := hnot
    let Lw : Submodule (R ⧸ P) M' := Submodule.map (LinearMap.toSpanSingleton (R ⧸ P) M' w) L
    have hLw_le : Lw ≤ W := by
      rintro _ ⟨r, _, rfl⟩
      exact W.smul_mem r hwW
    have hLw_ne : Lw ≠ ⊥ := by
      rw [Submodule.ne_bot_iff] at hLne ⊢
      obtain ⟨r, hrL, hr0⟩ := hLne
      refine ⟨r • w, ⟨r, hrL, rfl⟩, fun hrw => ?_⟩
      have hmem : r ∈ Submodule.comap (LinearMap.toSpanSingleton (R ⧸ P) M' w) ⊥ ⊓ L :=
        ⟨hrw, hrL⟩
      rw [hLdisj, Submodule.mem_bot] at hmem
      exact hr0 hmem
    have hNLw : N ⊓ Lw = ⊥ := by
      rw [eq_bot_iff, ← hdisj]
      exact inf_le_inf_left N hLw_le
    let eLw : ResMod P Lw ≃ₗ[R] ResMod P L :=
      (LinearEquiv.ofBijective
        (ResMod.map (P := P)
          { toFun := fun r : L => ⟨r.1 • w, ⟨r.1, r.2, rfl⟩⟩
            map_add' := fun a b => Subtype.ext (add_smul a.1 b.1 w)
            map_smul' := fun r a => Subtype.ext (mul_smul r a.1 w) })
        ⟨fun a b hab => by
          apply ResMod.ext; apply Subtype.ext
          have hsub : (a.val.1 - b.val.1) • w = 0 := by
            rw [sub_smul, sub_eq_zero]
            exact congrArg (fun x => x.val.1) hab
          have hmem : a.val.1 - b.val.1 ∈
              Submodule.comap (LinearMap.toSpanSingleton (R ⧸ P) M' w) ⊥ ⊓ L :=
            ⟨hsub, L.sub_mem a.val.2 b.val.2⟩
          rw [hLdisj, Submodule.mem_bot] at hmem
          exact sub_eq_zero.mp hmem,
        fun y => by
          obtain ⟨r, hrL, hrw⟩ := y.val.2
          exact ⟨⟨⟨r, hrL⟩⟩, ResMod.ext (Subtype.ext hrw)⟩⟩).symm
    have hpdLw : HasProjectiveDimensionLE (ModuleCat.of R (ResMod P Lw)) n := by
      haveI := hpd_leftIdeal L
      exact hasProjectiveDimensionLE_of_linearEquiv eLw n
    let fSup : (ResMod P N × ResMod P Lw) →ₗ[R] ResMod P ↥(N ⊔ Lw) :=
      { toFun := fun p =>
          ⟨⟨p.1.val.1 + p.2.val.1, Submodule.add_mem_sup p.1.val.2 p.2.val.2⟩⟩
        map_add' := fun p₁ p₂ => ResMod.ext (Subtype.ext (by
          change (p₁.1.val.1 + p₂.1.val.1) + (p₁.2.val.1 + p₂.2.val.1) =
            (p₁.1.val.1 + p₁.2.val.1) + (p₂.1.val.1 + p₂.2.val.1)
          abel))
        map_smul' := fun r p => ResMod.ext (Subtype.ext (by
          change Ideal.Quotient.mk P r • p.1.val.1 + Ideal.Quotient.mk P r • p.2.val.1 =
            Ideal.Quotient.mk P r • (p.1.val.1 + p.2.val.1)
          rw [smul_add])) }
    let eSup : ResMod P ↥(N ⊔ Lw) ≃ₗ[R] (ResMod P N × ResMod P Lw) :=
      (LinearEquiv.ofBijective fSup
        ⟨fun p₁ p₂ h => by
          have hval : p₁.1.val.1 - p₂.1.val.1 = p₂.2.val.1 - p₁.2.val.1 := by
            have h1 : p₁.1.val.1 + p₁.2.val.1 = p₂.1.val.1 + p₂.2.val.1 :=
              congrArg (fun x => x.val.1) h
            apply eq_of_sub_eq_zero
            calc (p₁.1.val.1 - p₂.1.val.1) - (p₂.2.val.1 - p₁.2.val.1)
                = (p₁.1.val.1 + p₁.2.val.1) - (p₂.1.val.1 + p₂.2.val.1) := by abel
              _ = 0 := sub_eq_zero.mpr h1
          have hmem : p₁.1.val.1 - p₂.1.val.1 ∈ N ⊓ Lw :=
            ⟨N.sub_mem p₁.1.val.2 p₂.1.val.2, hval ▸ Lw.sub_mem p₂.2.val.2 p₁.2.val.2⟩
          rw [hNLw, Submodule.mem_bot] at hmem
          exact Prod.ext (ResMod.ext (Subtype.ext (sub_eq_zero.mp hmem)))
            (ResMod.ext (Subtype.ext (sub_eq_zero.mp (hval.symm.trans hmem)).symm)),
        fun ⟨⟨z, hz⟩⟩ => by
          obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hz
          exact ⟨(⟨⟨a, ha⟩⟩, ⟨⟨b, hb⟩⟩), rfl⟩⟩).symm
    have hpdProd : HasProjectiveDimensionLE (ModuleCat.of R (ResMod P N × ResMod P Lw)) n :=
      hasProjectiveDimensionLE_prod n hNpd hpdLw
    have hpdSup : HasProjectiveDimensionLE (ModuleCat.of R (ResMod P ↥(N ⊔ Lw))) n :=
      hasProjectiveDimensionLE_of_linearEquiv eSup n
    have hNlt : N < N ⊔ Lw := by
      refine lt_of_le_of_ne le_sup_left ?_
      intro heq
      have hle : Lw ≤ N := by rw [heq]; exact le_sup_right
      have hbot : Lw ≤ ⊥ := by rw [← hNLw]; exact le_inf hle le_rfl
      exact hLw_ne (le_bot_iff.mp hbot)
    exact hNmax (N ⊔ Lw) hpdSup hNlt
  -- Step 5: Since N is essential in M', M' ⧸ N is Rbar-torsion, hence pd ≤ n.
  haveI : Module.Finite (R ⧸ P) (M' ⧸ N) := inferInstance
  have hpd_MN : HasProjectiveDimensionLE (ModuleCat.of R (ResMod P (M' ⧸ N))) n := by
    refine hasProjectiveDimensionLE_of_torsion_fg n P hess_pd fun q L hL => ?_
    induction q using Submodule.Quotient.induction_on with
    | H m =>
      let Lm : Submodule (R ⧸ P) M' := Submodule.map (LinearMap.toSpanSingleton (R ⧸ P) M' m) L
      by_cases hLm0 : Lm = ⊥
      · have hle : L ≤ Submodule.comap (LinearMap.toSpanSingleton (R ⧸ P) (M' ⧸ N) (Submodule.Quotient.mk m)) ⊥ := by
          intro r hr
          change r • (Submodule.Quotient.mk m : M' ⧸ N) = 0
          rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
          have h0 : r • m ∈ Lm := ⟨r, hr, rfl⟩
          rw [hLm0, Submodule.mem_bot] at h0
          rw [h0]
          exact N.zero_mem
        rw [inf_eq_right.mpr hle]
        exact hL
      · have hne := hN_ess Lm hLm0
        rw [Submodule.ne_bot_iff] at hne
        obtain ⟨y, ⟨hyN, ⟨r, hrL, rfl⟩⟩, hy0⟩ := hne
        rw [Submodule.ne_bot_iff]
        refine ⟨r, ⟨?_, hrL⟩, fun hr0 => hy0 (by rw [hr0, map_zero])⟩
        change r • (Submodule.Quotient.mk m : M' ⧸ N) = 0
        rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
        exact hyN
  have hSE_N := ResMod.shortExact_submodule (P := P) N
  have hpdM' : HasProjectiveDimensionLE (ModuleCat.of R (ResMod P M')) n :=
    hSE_N.hasProjectiveDimensionLT_X₂ (n + 1) hNpd hpd_MN
  have hSE_T := ResMod.shortExact_submodule (P := P) T
  exact hSE_T.hasProjectiveDimensionLT_X₂ (n + 1) hpdT hpdM'

/-- Unified core theorem: if for every prime two-sided ideal `P` that is maximal among annihilators
of finitely generated left `R`-modules with `pd > n`, every essential left ideal `E` of `R ⧸ P`
satisfies `pd_R(ResMod P ((R ⧸ P) ⧸ E)) ≤ n`, then `leftGlobalDim R ≤ n`. -/
private lemma leftGlobalDim_le_of_prime_essential_pd {R : Type} [Ring R]
    [IsNoetherianRing R] [IsNoetherianRing Rᵐᵒᵖ] (n : ℕ)
    (hsimp : ∀ (S : Type) [AddCommGroup S] [Module R S] [IsSimpleModule R S],
      projDim R (ModuleCat.of R S) ≤ (n : ℕ∞))
    (hcore : ∀ (P : Ideal R) [P.IsTwoSided],
      P ≠ ⊤ →
      (∀ a b : R, (∀ x : R, a * x * b ∈ P) → a ∈ P ∨ b ∈ P) →
      (∀ (Q : Ideal R) [Q.IsTwoSided], P < Q →
        ∀ (X : Type) [AddCommGroup X] [Module R X] [Module.Finite R X],
          (∀ r ∈ Q, ∀ x : X, r • x = 0) →
          HasProjectiveDimensionLE (ModuleCat.of R X) n) →
      ∀ E : Submodule (R ⧸ P) (R ⧸ P),
        (∀ L : Submodule (R ⧸ P) (R ⧸ P), L ≠ ⊥ → E ⊓ L ≠ ⊥) →
        HasProjectiveDimensionLE (ModuleCat.of R (ResMod P ((R ⧸ P) ⧸ E))) n) :
    leftGlobalDim R ≤ (n : ℕ∞) := by
  by_contra hnotgd
  -- By Auslander cyclic theorem, some cyclic module R ⧸ I has pd > n.
  have hex_cyc : ∃ I : Submodule R R, ¬ HasProjectiveDimensionLE (ModuleCat.of R (R ⧸ I)) n := by
    by_contra hall
    push Not at hall
    exact hnotgd (leftGlobalDim_le_of_cyclic n hall)
  obtain ⟨I₀, hI₀⟩ := hex_cyc
  -- Set of two-sided ideals that are annihilators of some finitely generated module with pd > n.
  let S_ann : Set (Ideal R) :=
    {A : Ideal R | ∃ (hA : A.IsTwoSided) (M : Type) (_ : AddCommGroup M) (_ : Module R M),
      Module.Finite R M ∧ (∀ r : R, r ∈ A ↔ ∀ m : M, r • m = 0) ∧
      ¬ HasProjectiveDimensionLE (ModuleCat.of R M) n}
  have hS_ne : S_ann.Nonempty := by
    let A₀ : Ideal R :=
      { carrier := {r : R | ∀ m : R ⧸ I₀, r • m = 0}
        add_mem' := fun {a b} ha hb m => by rw [add_smul, ha m, hb m, add_zero]
        zero_mem' := fun m => zero_smul R m
        smul_mem' := fun r {a} ha m => by rw [smul_eq_mul, mul_smul, ha m, smul_zero] }
    have hA₀_two : A₀.IsTwoSided := ⟨fun {a} b ha m => by
      change (a * b) • m = 0
      rw [mul_smul]
      exact ha (b • m)⟩
    exact ⟨A₀, hA₀_two, R ⧸ I₀, inferInstance, inferInstance, inferInstance, fun _ => Iff.rfl, hI₀⟩
  obtain ⟨P, ⟨hP_two, M₀, hAddM₀, hModM₀, hFinM₀, hP_ann, hM₀_notpd⟩, hPmax⟩ :=
    set_has_maximal_iff_noetherian.mpr (inferInstance : IsNoetherian R R) S_ann hS_ne
  letI := hP_two
  letI := hAddM₀
  letI := hModM₀
  letI := hFinM₀
  -- Maximality implies any f.g. R-module annihilated by a strictly larger two-sided ideal has pd ≤ n.
  have hstrict_pd : ∀ (Q : Ideal R) [Q.IsTwoSided], P < Q →
      ∀ (X : Type) [AddCommGroup X] [Module R X] [Module.Finite R X],
        (∀ r ∈ Q, ∀ x : X, r • x = 0) →
        HasProjectiveDimensionLE (ModuleCat.of R X) n := by
    intro Q hQ_two hPQ X _ _ _ hQann
    by_contra hXnot
    let AX : Ideal R :=
      { carrier := {r : R | ∀ x : X, r • x = 0}
        add_mem' := fun {a b} ha hb x => by rw [add_smul, ha x, hb x, add_zero]
        zero_mem' := fun x => zero_smul R x
        smul_mem' := fun r {a} ha x => by rw [smul_eq_mul, mul_smul, ha x, smul_zero] }
    have hAX_two : AX.IsTwoSided := ⟨fun {a} b ha x => by
      change (a * b) • x = 0
      rw [mul_smul]
      exact ha (b • x)⟩
    have hQle : Q ≤ AX := fun r hr x => hQann r hr x
    exact hPmax AX ⟨hAX_two, X, inferInstance, inferInstance, inferInstance,
      fun _ => Iff.rfl, hXnot⟩ (lt_of_lt_of_le hPQ hQle)
  -- P ≠ ⊤
  have hPtop : P ≠ ⊤ := by
    intro htop
    have h1 : (1 : R) ∈ P := htop.symm ▸ Submodule.mem_top
    have hsub : Subsingleton M₀ := ⟨fun a b => by
      have ha : a = 0 := by rw [← one_smul R a]; exact (hP_ann 1).mp h1 a
      have hb : b = 0 := by rw [← one_smul R b]; exact (hP_ann 1).mp h1 b
      rw [ha, hb]⟩
    have : Projective (ModuleCat.of R M₀) :=
      ⟨fun f _ _ => ⟨0, by ext x; rw [Subsingleton.elim x 0]; simp⟩⟩
    exact hM₀_notpd (hasProjectiveDimensionLT_of_ge _ 1 (n + 1) (Nat.succ_le_succ (Nat.zero_le n)))
  -- P is prime: (∀ x, a * x * b ∈ P) → a ∈ P ∨ b ∈ P
  have hPprime : ∀ a b : R, (∀ x : R, a * x * b ∈ P) → a ∈ P ∨ b ∈ P := by
    intro a b hab
    by_contra hnot
    push Not at hnot
    obtain ⟨haP, hbP⟩ := hnot
    -- Two-sided ideal generated by P and b:
    let B : Ideal R := P ⊔ Submodule.span R {u : R | ∃ y : R, u = b * y}
    have hB_two : B.IsTwoSided := ⟨fun {r} c hr => by
      change r * c ∈ P ⊔ Submodule.span R {u : R | ∃ y : R, u = b * y}
      obtain ⟨p, hp, q, hq, rfl⟩ := Submodule.mem_sup.mp hr
      rw [add_mul]
      refine Submodule.add_mem _ (Submodule.mem_sup_left (Ideal.mul_mem_right c P hp)) ?_
      refine Submodule.mem_sup_right ?_
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hq
      · rintro _ ⟨y, rfl⟩
        exact Submodule.subset_span ⟨y * c, mul_assoc b y c⟩
      · rw [zero_mul]; exact Submodule.zero_mem _
      · intro x₁ x₂ _ _ hx₁ hx₂
        rw [add_mul]; exact Submodule.add_mem _ hx₁ hx₂
      · intro s x _ hx
        rw [smul_eq_mul, mul_assoc]
        exact Submodule.smul_mem _ s hx⟩
    have hPB : P < B := by
      refine lt_of_le_of_ne (fun x hx => Submodule.mem_sup_left hx) ?_
      intro heq
      apply hbP
      have hbB : b ∈ B := Submodule.mem_sup_right (Submodule.subset_span ⟨1, (mul_one b).symm⟩)
      rwa [← heq] at hbB
    let A : Ideal R := P ⊔ Submodule.span R {u : R | ∃ y : R, u = a * y}
    have hA_two : A.IsTwoSided := ⟨fun {r} c hr => by
      change r * c ∈ P ⊔ Submodule.span R {u : R | ∃ y : R, u = a * y}
      obtain ⟨p, hp, q, hq, rfl⟩ := Submodule.mem_sup.mp hr
      rw [add_mul]
      refine Submodule.add_mem _ (Submodule.mem_sup_left (Ideal.mul_mem_right c P hp)) ?_
      refine Submodule.mem_sup_right ?_
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hq
      · rintro _ ⟨y, rfl⟩
        exact Submodule.subset_span ⟨y * c, mul_assoc a y c⟩
      · rw [zero_mul]; exact Submodule.zero_mem _
      · intro x₁ x₂ _ _ hx₁ hx₂
        rw [add_mul]; exact Submodule.add_mem _ hx₁ hx₂
      · intro s x _ hx
        rw [smul_eq_mul, mul_assoc]
        exact Submodule.smul_mem _ s hx⟩
    have hPA : P < A := by
      refine lt_of_le_of_ne (fun x hx => Submodule.mem_sup_left hx) ?_
      intro heq
      apply haP
      have haA : a ∈ A := Submodule.mem_sup_right (Submodule.subset_span ⟨1, (mul_one a).symm⟩)
      rwa [← heq] at haA
    have hAB : ∀ r ∈ A, ∀ s ∈ B, r * s ∈ P := by
      intro r hr s hs
      obtain ⟨p₁, hp₁, q₁, hq₁, rfl⟩ := Submodule.mem_sup.mp hr
      obtain ⟨p₂, hp₂, q₂, hq₂, rfl⟩ := Submodule.mem_sup.mp hs
      rw [add_mul, mul_add, mul_add]
      refine P.add_mem (P.add_mem (Ideal.mul_mem_right p₂ P hp₁) (Ideal.mul_mem_right q₂ P hp₁))
        (P.add_mem (Ideal.mul_mem_left P q₁ hp₂) ?_)
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hq₁
      · rintro _ ⟨y, rfl⟩
        have hq₂_all : ∀ y' : R, (a * y') * q₂ ∈ P := by
          refine Submodule.span_induction ?_ ?_ ?_ ?_ hq₂
          · rintro _ ⟨z, rfl⟩ y'
            have h1 : (a * y') * (b * z) = (a * y' * b) * z := by simp [mul_assoc]
            rw [h1]
            exact Ideal.mul_mem_right z P (hab y')
          · intro y'; rw [mul_zero]; exact P.zero_mem
          · intro u₁ u₂ _ _ hu₁ hu₂ y'
            rw [mul_add]; exact P.add_mem (hu₁ y') (hu₂ y')
          · intro t u _ hu y'
            have h1 : (a * y') * (t • u) = (a * (y' * t)) * u := by simp [smul_eq_mul, mul_assoc]
            rw [h1]
            exact hu (y' * t)
        exact hq₂_all y
      · rw [zero_mul]; exact P.zero_mem
      · intro u₁ u₂ _ _ hu₁ hu₂
        rw [add_mul]; exact P.add_mem hu₁ hu₂
      · intro t u _ hu
        rw [smul_eq_mul, mul_assoc]
        exact Ideal.mul_mem_left P t hu
    let N : Submodule R M₀ := Submodule.span R {x : M₀ | ∃ s ∈ B, ∃ m : M₀, x = s • m}
    haveI : Module.Finite R N := inferInstance
    haveI : Module.Finite R (M₀ ⧸ N) := inferInstance
    have hpdN : HasProjectiveDimensionLE (ModuleCat.of R N) n := by
      refine hstrict_pd A hPA N fun r hr ⟨x, hxN⟩ => Subtype.ext ?_
      change r • x = 0
      have hx_all : ∀ r' : R, r' ∈ A → r' • x = 0 := by
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hxN
        · rintro _ ⟨s, hsB, m, rfl⟩ r' hr'
          rw [← mul_smul]
          exact (hP_ann (r' * s)).mp (hAB r' hr' s hsB) m
        · intro r' _; exact smul_zero r'
        · intro u₁ u₂ _ _ hu₁ hu₂ r' hr'
          rw [smul_add, hu₁ r' hr', hu₂ r' hr', add_zero]
        · intro t u _ hu r' hr'
          rw [← mul_smul]
          exact hu (r' * t) (A.mul_mem_right t hr')
      exact hx_all r hr
    have hpdQ : HasProjectiveDimensionLE (ModuleCat.of R (M₀ ⧸ N)) n := by
      refine hstrict_pd B hPB (M₀ ⧸ N) fun s hsB q => ?_
      induction q using Submodule.Quotient.induction_on with
      | H m =>
        rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
        exact Submodule.subset_span ⟨s, hsB, m, rfl⟩
    have hSE := shortExact_submodule R N
    exact hM₀_notpd (hSE.hasProjectiveDimensionLT_X₂ (n + 1) hpdN hpdQ)
  -- R ⧸ P is prime
  have hRbar_prime : ∀ a b : R ⧸ P, (∀ x : R ⧸ P, a * x * b = 0) → a = 0 ∨ b = 0 := by
    intro a b hab
    obtain ⟨ra, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨rb, rfl⟩ := Ideal.Quotient.mk_surjective b
    have h1 : ∀ x : R, ra * x * rb ∈ P := fun x => by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_mul, map_mul]
      exact hab (Ideal.Quotient.mk P x)
    rcases hPprime ra rb h1 with ha | hb
    · exact Or.inl (Ideal.Quotient.eq_zero_iff_mem.mpr ha)
    · exact Or.inr (Ideal.Quotient.eq_zero_iff_mem.mpr hb)
  have hess_pd := hcore P hPtop hPprime hstrict_pd
  have hpdRbar : HasProjectiveDimensionLE (ModuleCat.of R (ResMod P (R ⧸ P))) n :=
    hasProjectiveDimensionLE_prime_quot n hsimp P hRbar_prime hess_pd
  -- View M₀ as a finitely generated (R ⧸ P)-module via QuotMod!
  have hPkill : ∀ r ∈ P, ∀ m : M₀, r • m = 0 := fun r hr => (hP_ann r).mp hr
  letI : Module (R ⧸ P) (QuotMod P M₀) := QuotMod.mkModule hPkill
  haveI : Module.Finite (R ⧸ P) (QuotMod P M₀) := QuotMod.finite_of_finite hPkill
  have hpdRes : HasProjectiveDimensionLE (ModuleCat.of R (ResMod P (QuotMod P M₀))) n :=
    hasProjectiveDimensionLE_of_fg_over_prime n P hRbar_prime hess_pd hpdRbar
  exact hM₀_notpd (hasProjectiveDimensionLE_of_linearEquiv (QuotMod.resEquiv hPkill).symm n)

end PrimeFactorEngine

section KrullOneQuot

private lemma hasKrullDevLe_quot {R : Type} [Ring R] (P : Ideal R) [P.IsTwoSided]
    (hkrull : HasKrullDevLe 1 (Set.univ : Set (Submodule R R))) :
    HasKrullDevLe 1 (Set.univ : Set (Submodule (R ⧸ P) (R ⧸ P))) := by
  let pull : Submodule (R ⧸ P) (R ⧸ P) → Submodule R R := fun U =>
    { carrier := {r : R | Ideal.Quotient.mk P r ∈ U}
      add_mem' := fun ha hb => by
        change Ideal.Quotient.mk P (_ + _) ∈ U
        rw [map_add]
        exact U.add_mem ha hb
      zero_mem' := by
        change Ideal.Quotient.mk P 0 ∈ U
        rw [map_zero]
        exact U.zero_mem
      smul_mem' := fun r _ ha => by
        change Ideal.Quotient.mk P (r * _) ∈ U
        rw [map_mul]
        exact U.smul_mem (Ideal.Quotient.mk P r) ha }
  have hpull_mono : ∀ {U V : Submodule (R ⧸ P) (R ⧸ P)}, U ≤ V → pull U ≤ pull V :=
    fun h _ hr => h hr
  have hpull_inj : ∀ {U V : Submodule (R ⧸ P) (R ⧸ P)}, pull U = pull V → U = V := by
    intro U V h
    ext q
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective q
    exact Set.ext_iff.mp (congrArg SetLike.coe h) r
  intro a _ ha_anti
  obtain ⟨N, hN⟩ := hkrull (fun i => pull (a i)) (fun _ => Set.mem_univ _)
    (fun i => hpull_mono (ha_anti i))
  refine ⟨N, fun i hi => ?_⟩
  have hN0 := hN i hi
  intro c hc_mem hc_anti
  obtain ⟨M, hM⟩ := hN0 (fun j => pull (c j))
    (fun j => ⟨Set.mem_univ _, hpull_mono (hc_mem j).2.1, hpull_mono (hc_mem j).2.2⟩)
    (fun j => hpull_mono (hc_anti j))
  exact ⟨M, fun j hj => hpull_inj (hM j hj)⟩

private lemma isArtinian_quotient_of_right_regular_krull1 {A : Type} [Ring A]
    (hkrull : HasKrullDevLe 1 (Set.univ : Set (Submodule A A)))
    (E : Submodule A A) {c : A} (hcE : c ∈ E) (hcreg : ∀ x : A, x * c = 0 → x = 0) :
    IsArtinian A (A ⧸ E) := by
  rw [isArtinian_iff]
  let a : ℕ → Submodule A A := fun i => Submodule.span A ({c ^ i} : Set A)
  have ha_anti : ∀ i, a (i + 1) ≤ a i := by
    intro i
    refine Submodule.span_le.mpr ?_
    rintro _ rfl
    rw [pow_succ']
    exact Submodule.smul_mem _ c (Submodule.subset_span rfl)
  obtain ⟨N, hN⟩ := hkrull a (fun _ => Set.mem_univ _) ha_anti
  have hN0 : HasKrullDevLe 0 {x ∈ (Set.univ : Set (Submodule A A)) | a (N + 1) ≤ x ∧ x ≤ a N} :=
    hN N le_rfl
  let mulR : A →ₗ[A] A :=
    { toFun := fun x => x * c ^ N
      map_add' := fun x y => add_mul x y (c ^ N)
      map_smul' := fun r x => by
        simp only [smul_eq_mul, RingHom.id_apply, mul_assoc] }
  have hmulR_inj : Function.Injective mulR := by
    intro x y hxy
    have hsub : (x - y) * c ^ N = 0 := by
      rw [sub_mul]
      exact sub_eq_zero.mpr hxy
    exact sub_eq_zero.mp (regular_pow hcreg N (x - y) hsub)
  rw [RelEmbedding.wellFounded_iff_isEmpty]
  refine ⟨fun f => ?_⟩
  let b : ℕ → Submodule A A := fun i => Submodule.comap E.mkQ (f i)
  have hb_strict : ∀ i, b (i + 1) < b i := by
    intro i
    have hlt : f (i + 1) < f i := f.map_rel_iff.mpr (Nat.lt_succ_self i)
    refine lt_of_le_of_ne (Submodule.comap_mono hlt.le) ?_
    intro heq
    have hmap : Submodule.map E.mkQ (b (i + 1)) = Submodule.map E.mkQ (b i) := congrArg _ heq
    rw [Submodule.map_comap_eq_of_surjective (Submodule.mkQ_surjective E),
      Submodule.map_comap_eq_of_surjective (Submodule.mkQ_surjective E)] at hmap
    exact hlt.ne hmap
  let d : ℕ → Submodule A A := fun i => Submodule.map mulR (b i)
  have hd_mem : ∀ i, d i ∈ {x ∈ (Set.univ : Set (Submodule A A)) | a (N + 1) ≤ x ∧ x ≤ a N} := by
    intro i
    refine ⟨Set.mem_univ _, ?_, ?_⟩
    · refine Submodule.span_le.mpr ?_
      rintro _ rfl
      refine ⟨c, ?_, ?_⟩
      · change E.mkQ c ∈ f i
        have h0 : E.mkQ c = 0 := (Submodule.Quotient.mk_eq_zero E).mpr hcE
        rw [h0]
        exact (f i).zero_mem
      · change c * c ^ N = c ^ (N + 1)
        rw [pow_succ']
    · rintro y ⟨x, _, rfl⟩
      change x * c ^ N ∈ Submodule.span A ({c ^ N} : Set A)
      exact Submodule.smul_mem _ x (Submodule.subset_span rfl)
  have hd_anti : ∀ i, d (i + 1) ≤ d i := fun i => Submodule.map_mono (hb_strict i).le
  obtain ⟨M, hM⟩ := hN0 d hd_mem hd_anti
  have heq : d (M + 1) = d M := hM M le_rfl
  have hb_eq : b (M + 1) = b M := Submodule.map_injective_of_injective hmulR_inj heq
  exact (hb_strict M).ne hb_eq

end KrullOneQuot

theorem h2_proof : OMA.R_mo_289562_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1.H2 := by
  intro R _ _ _ n _ hkrull hsimp J
  have hgd : leftGlobalDim R ≤ (n : ℕ∞) := by
    refine leftGlobalDim_le_of_prime_essential_pd n hsimp ?_
    intro P hPtwo _ hPprime _ E hE
    haveI : IsNoetherianRing (R ⧸ P) := isNoetherianRing_quot P
    haveI : IsNoetherianRing (R ⧸ P)ᵐᵒᵖ := isNoetherianRing_quot_op P
    have hsp : ∀ a : R ⧸ P, (∀ x : R ⧸ P, a * x * a = 0) → a = 0 := by
      intro a ha
      obtain ⟨ra, rfl⟩ := Ideal.Quotient.mk_surjective a
      have h1 : ∀ x : R, ra * x * ra ∈ P := fun x => by
        rw [← Ideal.Quotient.eq_zero_iff_mem, map_mul, map_mul]
        exact ha (Ideal.Quotient.mk P x)
      exact Ideal.Quotient.eq_zero_iff_mem.mpr ((hPprime ra ra h1).elim id id)
    obtain ⟨c, hcE, hcreg⟩ := exists_right_regular_of_essential hsp E hE
    have hkrullP : HasKrullDevLe 1 (Set.univ : Set (Submodule (R ⧸ P) (R ⧸ P))) :=
      hasKrullDevLe_quot P hkrull
    haveI : IsArtinian (R ⧸ P) ((R ⧸ P) ⧸ E) :=
      isArtinian_quotient_of_right_regular_krull1 hkrullP E hcE hcreg
    haveI : IsArtinian R (ResMod P ((R ⧸ P) ⧸ E)) := ResMod.isArtinian_of_isArtinian
    haveI : Module.Finite (R ⧸ P) ((R ⧸ P) ⧸ E) := inferInstance
    haveI : Module.Finite R (ResMod P ((R ⧸ P) ⧸ E)) := ResMod.finite_of_finite
    have hfl : IsFiniteLength R (ResMod P ((R ⧸ P) ⧸ E)) :=
      isFiniteLength_iff_isNoetherian_isArtinian.mpr ⟨inferInstance, inferInstance⟩
    exact hasProjectiveDimensionLE_of_isFiniteLength n hsimp hfl
  have hidJ : HasInjectiveDimensionLE (OpCharDual.obj (ModuleCat.of Rᵐᵒᵖ (Rᵐᵒᵖ ⧸ J))) n :=
    (leftGlobalDim_le_iff_forall_hasInjectiveDimensionLE n).mp hgd
      (OpCharDual.obj (ModuleCat.of Rᵐᵒᵖ (Rᵐᵒᵖ ⧸ J)))
  have hpdJ : HasProjectiveDimensionLE (ModuleCat.of Rᵐᵒᵖ (Rᵐᵒᵖ ⧸ J)) n :=
    OpCharDual.hasProjectiveDimensionLE_of_hasInjectiveDimensionLE (ModuleCat.of Rᵐᵒᵖ (Rᵐᵒᵖ ⧸ J)) n
  exact lt_of_le_of_lt ((projDim_le_iff (ModuleCat.of Rᵐᵒᵖ (Rᵐᵒᵖ ⧸ J)) n).mpr hpdJ)
    (WithTop.coe_lt_top n)

end OMA.P_mo_289562_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2

theorem OMA.solution : OMA.R_mo_289562_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1.H2 :=
  OMA.P_mo_289562_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2.h2_proof
