import OMAReductions.R_mo_254522_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_254522_R1_H1

open CategoryTheory

section Coind

variable {K A V : Type} [Field K] [Ring A] [Algebra K A] [AddCommGroup V] [Module K V]

variable (K A V) in
/-- The coinduced module `Hom_K(A, V)` with `(a • φ) x = φ (x * a)`. -/
abbrev Coind := A →ₗ[K] V

instance coindModule : Module A (Coind K A V) where
  smul a φ :=
    { toFun := fun x => φ (x * a)
      map_add' := fun x y => by rw [add_mul, map_add]
      map_smul' := fun c x => by rw [smul_mul_assoc, map_smul]; rfl }
  one_smul φ := LinearMap.ext fun x => show φ (x * 1) = φ x by rw [mul_one]
  mul_smul a b φ := LinearMap.ext fun x =>
    show φ (x * (a * b)) = φ (x * a * b) by rw [mul_assoc]
  smul_zero a := LinearMap.ext fun x => rfl
  smul_add a φ ψ := LinearMap.ext fun x => rfl
  add_smul a b φ := LinearMap.ext fun x =>
    show φ (x * (a + b)) = φ (x * a) + φ (x * b) by rw [mul_add, map_add]
  zero_smul φ := LinearMap.ext fun x => show φ (x * 0) = 0 by rw [mul_zero, map_zero]

lemma coind_smul_apply (a : A) (φ : Coind K A V) (x : A) : (a • φ) x = φ (x * a) := rfl

instance coindTower : IsScalarTower K A (Coind K A V) :=
  ⟨fun c a φ => LinearMap.ext fun x => by
    rw [coind_smul_apply, LinearMap.smul_apply, coind_smul_apply, mul_smul_comm, map_smul]⟩

lemma coind_baer : Module.Baer A (Coind K A V) := by
  intro I g
  let g0 : (I.restrictScalars K) →ₗ[K] V :=
    { toFun := fun x => (g ⟨x.1, x.2⟩) 1
      map_add' := fun x y => by
        show (g ⟨(x + y).1, (x + y).2⟩) 1 = _
        rw [show (⟨(x + y).1, (x + y).2⟩ : I) = ⟨x.1, x.2⟩ + ⟨y.1, y.2⟩ from rfl, map_add]
        rfl
      map_smul' := fun c x => by
        show (g ⟨(c • x).1, (c • x).2⟩) 1 = (RingHom.id K) c • (g ⟨x.1, x.2⟩) 1
        have e : (⟨(c • x).1, (c • x).2⟩ : I) = algebraMap K A c • (⟨x.1, x.2⟩ : I) :=
          Subtype.ext (Algebra.smul_def c x.1)
        rw [e, map_smul, coind_smul_apply, one_mul, Algebra.algebraMap_eq_smul_one, map_smul]
        rfl }
  obtain ⟨h0, hh0⟩ := LinearMap.exists_extend g0
  refine ⟨LinearMap.toSpanSingleton A (Coind K A V) h0, fun x hx => ?_⟩
  apply LinearMap.ext
  intro y
  rw [LinearMap.toSpanSingleton_apply, coind_smul_apply]
  have hyx : y * x ∈ I := I.smul_mem y hx
  have h1 := LinearMap.congr_fun hh0 ⟨y * x, hyx⟩
  rw [LinearMap.comp_apply, Submodule.subtype_apply] at h1
  rw [h1]
  show (g ⟨y * x, hyx⟩) 1 = _
  have e : (⟨y * x, hyx⟩ : I) = y • (⟨x, hx⟩ : I) := rfl
  rw [e, map_smul, coind_smul_apply, one_mul]

end Coind

lemma exists_inj {K A : Type} [Field K] [Ring A] [Algebra K A] [Module.Finite K A]
    (M : ModuleCat.{0} A) (hM : IsFiniteLength A M) :
    ∃ (I : ModuleCat.{0} A) (f : M ⟶ I), Mono f ∧ Injective I ∧ IsFiniteLength A I := by
  letI : Module K M := Module.compHom M (algebraMap K A)
  haveI : IsScalarTower K A M := ⟨fun c a m => by
    show (c • a) • m = algebraMap K A c • (a • m)
    rw [Algebra.smul_def, mul_smul]⟩
  haveI : IsNoetherian A M := (isFiniteLength_iff_isNoetherian_isArtinian.mp hM).1
  haveI : Module.Finite K M := Module.Finite.trans A M
  let ι : M →ₗ[A] Coind K A M :=
    { toFun := fun m => (LinearMap.toSpanSingleton A M m).restrictScalars K
      map_add' := fun m n => LinearMap.ext fun x => smul_add x m n
      map_smul' := fun a m => LinearMap.ext fun x => by
        show x • a • m = (x * a) • m
        rw [mul_smul] }
  have hι : Function.Injective ι := fun m n h => by
    have := LinearMap.congr_fun h 1
    change (1 : A) • m = (1 : A) • n at this
    rwa [one_smul, one_smul] at this
  haveI : Module.Injective A (Coind K A M) := Module.Baer.injective coind_baer
  refine ⟨ModuleCat.of A (Coind K A M), ModuleCat.ofHom ι, ?_, ?_, ?_⟩
  · exact (ModuleCat.mono_iff_injective _).mpr hι
  · exact Module.injective_object_of_injective_module A _
  · exact isFiniteLength_iff_isNoetherian_isArtinian.mpr
      ⟨isNoetherian_of_tower K inferInstance, isArtinian_of_tower K inferInstance⟩

lemma envelope (K A : Type) [Field K] [Ring A] [Algebra K A] [Module.Finite K A]
    (M : ModuleCat.{0} A) (hM : IsFiniteLength A M) :
    ∃ (I : ModuleCat.{0} A) (f : M ⟶ I), Mono f ∧ Injective I ∧
        IsFiniteLength A I ∧ ∀ e : I ⟶ I, f ≫ e = f → IsIso e := by
  classical
  let P : ℕ → Prop := fun n => ∃ (I : ModuleCat.{0} A) (f : M ⟶ I), Mono f ∧ Injective I ∧
        IsFiniteLength A I ∧ Module.length A I = n
  have hP : ∃ n, P n := by
    obtain ⟨I, f, h1, h2, h3⟩ := exists_inj (K := K) M hM
    obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp (Module.length_ne_top_iff.mpr h3)
    exact ⟨n, I, f, h1, h2, h3, hn.symm⟩
  obtain ⟨I, f, h1, h2, h3, hlen⟩ := Nat.find_spec hP
  refine ⟨I, f, h1, h2, h3, fun e he => ?_⟩
  haveI : IsNoetherian A I := (isFiniteLength_iff_isNoetherian_isArtinian.mp h3).1
  haveI : IsArtinian A I := (isFiniteLength_iff_isNoetherian_isArtinian.mp h3).2
  let φ : Module.End A I := e.hom
  obtain ⟨N, hc, hN⟩ :=
    (φ.eventually_isCompl_ker_pow_range_pow.and (Filter.eventually_ge_atTop 1)).exists
  have hfix : ∀ m, φ (f.hom m) = f.hom m := fun m => by
    have := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom he) m
    exact this
  have hfixN : ∀ k : ℕ, ∀ m, (φ ^ k) (f.hom m) = f.hom m := by
    intro k
    induction k with
    | zero => intro m; rw [pow_zero]; rfl
    | succ k ih => intro m; rw [pow_succ, Module.End.mul_apply, hfix, ih]
  have htop : LinearMap.range (φ ^ N) = ⊤ := by
    by_contra hne
    let R := LinearMap.range (φ ^ N)
    let p : I →ₗ[A] R := LinearMap.linearProjOfIsCompl (LinearMap.ker (φ ^ N)) R.subtype
      R.injective_subtype (by rw [Submodule.range_subtype]; exact hc.symm)
    haveI : Module.Injective A I := Module.injective_module_of_injective_object (inj := h2) A I
    haveI : Module.Injective A R := ⟨fun X Y _ _ _ _ g hg k => by
      obtain ⟨h, hh⟩ := Module.Injective.out g hg (R.subtype ∘ₗ k)
      exact ⟨p ∘ₗ h, fun x => by
        rw [LinearMap.comp_apply, hh, LinearMap.comp_apply,
          LinearMap.linearProjOfIsCompl_apply_left]⟩⟩
    let f' : M →ₗ[A] R := LinearMap.codRestrict R f.hom
      (fun m => LinearMap.mem_range.mpr ⟨f.hom m, hfixN N m⟩)
    have hlt : Module.length A R < Module.length A I := Submodule.length_lt hne
    obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp (Module.length_ne_top (R := A) (M := R))
    have hmono : Mono (ModuleCat.ofHom f') := by
      rw [ModuleCat.mono_iff_injective]
      intro a b hab
      exact (ModuleCat.mono_iff_injective f).mp h1 (congrArg Subtype.val hab)
    have hmP : P m := ⟨ModuleCat.of A R, ModuleCat.ofHom f', hmono,
      Module.injective_object_of_injective_module A R,
      isFiniteLength_iff_isNoetherian_isArtinian.mpr ⟨inferInstance, inferInstance⟩, hm.symm⟩
    have hmin := Nat.find_min' hP hmP
    rw [hlen, ← hm] at hlt
    have hlt' : m < Nat.find hP := by exact_mod_cast hlt
    omega
  have hsurjN : Function.Surjective (φ ^ N) := LinearMap.range_eq_top.mp htop
  have hsurj : Function.Surjective φ := by
    obtain ⟨k, rfl⟩ : ∃ k, N = k + 1 := ⟨N - 1, by omega⟩
    intro y
    obtain ⟨x, hx⟩ := hsurjN y
    exact ⟨(φ ^ k) x, by rw [← Module.End.mul_apply, ← pow_succ']; exact hx⟩
  have hinj := IsNoetherian.injective_of_surjective_endomorphism φ hsurj
  exact (ConcreteCategory.isIso_iff_bijective e).mpr ⟨hinj, hsurj⟩

end OMA.P_mo_254522_R1_H1

theorem OMA.solution : OMA.R_mo_254522_R1.H1 := by
  intro K A _ _ _ _ M hM
  exact OMA.P_mo_254522_R1_H1.envelope K A M hM
