import OMAStatements.S_mo_254522

-- Reduction mo-254522.R1 of Bound for the global dimension of higher Auslander algebras
-- Credit: @MonMothma1ABY
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_mo_254522_R1

open OMA.S_mo_254522 CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian

universe u

-- Both subproblems concern fields and algebras in Type. The descent
-- argument below transfers the result to an arbitrary universe.
-- A finite length module has a finite minimal injective extension.
def H1 : Prop :=
  ∀ (K A : Type) [Field K] [Ring A] [Algebra K A] [Module.Finite K A],
    ∀ M : ModuleCat.{0} A, IsFiniteLength A M →
      ∃ (I : ModuleCat.{0} A) (f : M ⟶ I), Mono f ∧ Injective I ∧
        IsFiniteLength A I ∧ ∀ e : I ⟶ I, f ≫ e = f → IsIso e

-- Consider n layers with increasing projective dimensions and the same
-- simple quotients up to isomorphism. For some forward pair, all composites
-- through finite projective-injectives should land in the chosen maximal
-- proper semisimple submodule. This is the local assertion still needed.
def H2 : Prop :=
  ∀ (K A : Type) [Field K] [Ring A] [Algebra K A] [Module.Finite K A],
    ∀ (n d : ℕ) (S : Fin n → ModuleCat.{0} A),
    2 ≤ n → IsConnectedRing A → IsHigherAuslanderOfDimension A d →
    (∀ i, Simple (S i)) →
    (∀ M : ModuleCat.{0} A, Simple M → ∃! i : Fin n, Nonempty (S i ≅ M)) →
    ∀ (r : Fin n → ℕ) (X : Fin n → ModuleCat.{0} A)
      (L : ∀ i, Submodule A (X i)), StrictMono r →
    (∀ i, 0 < r i ∧ r i ≤ d ∧ IsFiniteLength A (X i) ∧
      HasProjectiveDimensionLE (X i) (r i) ∧ ¬ HasProjectiveDimensionLT (X i) (r i) ∧
      DominantDimensionAtLeast (d-r i) (X i) ∧
      (∀ (P : ModuleCat.{0} A) (g : X i ⟶ P), Projective P → Epi g → IsZero P) ∧
      (∀ P : ModuleCat.{0} A, HasProjectiveDimensionLE P (r i) →
        ∀ e : Ext P (X i) 1, e = 0) ∧
      L i ≠ ⊤ ∧ IsSemisimpleModule A (L i) ∧
      ∀ T : Submodule A (X i), L i < T → IsSemisimpleModule A T → T = ⊤) →
    (∀ i j k, Nontrivial (X i ⟶ S k) ↔ Nontrivial (X j ⟶ S k)) →
    ∃ i j, i < j ∧ ∀ (P : ModuleCat.{0} A), IsFiniteLength A P →
      Projective P → Injective P → ∀ (u : X i ⟶ P) (v : P ⟶ X j) (x : X i),
      (u ≫ v).hom x ∈ L j

section

variable {A : Type u} [Ring A] {M I : ModuleCat.{u} A}

lemma dom_of_zero (h : IsZero M) (d : ℕ) : DominantDimensionAtLeast d M := by
  induction d generalizing M with
  | zero => trivial
  | succ d ih =>
    rw [DominantDimensionAtLeast]
    refine ⟨M, 𝟙 M, inferInstance, h.injective, h.projective, ih ?_⟩
    exact isZero_cokernel_of_epi _

lemma dom_of_injective_projective (h : Injective M) (p : Projective M) (d : ℕ) :
    DominantDimensionAtLeast d M := by
  cases d with
  | zero => trivial
  | succ d =>
    rw [DominantDimensionAtLeast]
    exact ⟨M, 𝟙 M, inferInstance, h, p, dom_of_zero (isZero_cokernel_of_epi _) d⟩

lemma seq_exact (f : M ⟶ I) [Mono f] :
    (ShortComplex.mk f (cokernel.π f) (cokernel.condition f)).ShortExact :=
  ShortComplex.ShortExact.mk (ShortComplex.exact_cokernel f)

lemma sub_seq {X : Type u} [AddCommGroup X] [Module A X] (N : Submodule A X) :
    (ShortComplex.mk (ModuleCat.ofHom N.subtype) (ModuleCat.ofHom N.mkQ)
      (by ext x; exact (LinearMap.exact_subtype_mkQ N (N.subtype x)).mpr ⟨x,rfl⟩)).ShortExact := by
  refine ShortComplex.ShortExact.mk ?_ (mono_f := ?_) (epi_g := ?_)
  · exact (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mpr
      (LinearMap.exact_subtype_mkQ N)
  · exact (ModuleCat.mono_iff_injective _).mpr N.subtype_injective
  · exact (ModuleCat.epi_iff_surjective _).mpr N.mkQ_surjective

-- Minimality rules out any nonzero projective quotient of the next layer.
lemma min_image_no_quot (u : M ⟶ I)
    (hmin : ∀ a : I ⟶ I, u ≫ a = u → Epi a)
    {P : ModuleCat.{u} A} (g : cokernel u ⟶ P) [Projective P] [Epi g] :
    IsZero P := by
  let q := cokernel.π u ≫ g
  have hq : Epi q := by unfold q; infer_instance
  obtain ⟨s, hs⟩ := Projective.factors (𝟙 P) q
  have hu : u ≫ q = 0 := by simp [q]
  have he : Epi (𝟙 I - q ≫ s) := hmin _ (by
    rw [Preadditive.comp_sub, Category.comp_id, ←Category.assoc, hu, zero_comp, sub_zero])
  have h0 : q = 0 := by
    apply (cancel_epi (𝟙 I - q ≫ s)).mp
    rw [Preadditive.sub_comp, Category.id_comp, Category.assoc, hs, Category.comp_id, sub_self, comp_zero]
  have hsur := (ModuleCat.epi_iff_surjective q).mp hq
  apply ModuleCat.isZero_iff_subsingleton.mpr
  constructor
  intro x y
  obtain ⟨z, rfl⟩ := hsur x
  obtain ⟨w, rfl⟩ := hsur y
  rw [h0]
  rfl

lemma coker_retract {X J : ModuleCat.{u} A} (u : M ⟶ I) (f : X ⟶ J)
    (a : I ⟶ J) (b : J ⟶ I) (i : M ⟶ X) (p : X ⟶ M)
    (ha : u ≫ a = i ≫ f) (hb : f ≫ b = p ≫ u) (hab : a ≫ b = 𝟙 I) :
    Nonempty (Retract (cokernel u) (cokernel f)) := by
  let v := cokernel.desc u (a ≫ cokernel.π f) (by
    rw [← Category.assoc, ha, Category.assoc, cokernel.condition, comp_zero])
  let w := cokernel.desc f (b ≫ cokernel.π u) (by
    rw [← Category.assoc, hb, Category.assoc, cokernel.condition, comp_zero])
  refine ⟨⟨v, w, ?_⟩⟩
  apply (cancel_epi (cokernel.π u)).mp
  unfold v w
  rw [cokernel.π_desc_assoc, Category.assoc, cokernel.π_desc, ←Category.assoc,
    hab, Category.id_comp, Category.comp_id]

-- Compare a finite envelope to a possibly infinite witness. The induced
-- retraction on cokernels lets us repeat the comparison on the tail.
lemma minimal_step
    (henv : ∀ M : ModuleCat.{u} A, IsFiniteLength A M →
      ∃ (I : ModuleCat.{u} A) (f : M ⟶ I), Mono f ∧ Injective I ∧
        IsFiniteLength A I ∧ ∀ e : I ⟶ I, f ≫ e = f → IsIso e)
    (M : ModuleCat.{u} A) (t : ℕ) (hf : IsFiniteLength A M)
    {X : ModuleCat.{u} A} (r : Retract M X)
    (hd : DominantDimensionAtLeast (t+1) X) :
    ∃ (I : ModuleCat.{u} A) (u : M ⟶ I), Mono u ∧ Injective I ∧ Projective I ∧
      IsFiniteLength A I ∧ DominantDimensionAtLeast t (cokernel u) ∧
      ∀ (P : ModuleCat.{u} A) (g : cokernel u ⟶ P), Projective P → Epi g → IsZero P := by
  induction t generalizing M X with
  | _ =>
    rw [DominantDimensionAtLeast] at hd
    obtain ⟨J, f, hm, hj, hp, hc⟩ := hd
    obtain ⟨I, u, hu, hi, hI, he⟩ := henv M hf
    obtain ⟨a, ha⟩ := Injective.factors (r.i ≫ f) u
    obtain ⟨b, hb⟩ := Injective.factors (r.r ≫ u) f
    have heq : u ≫ (a ≫ b) = u := by
      rw [←Category.assoc, ha, Category.assoc, hb, ←Category.assoc, r.retract, Category.id_comp]
    have hiso := he _ heq
    let c := b ≫ inv (a ≫ b)
    have hac : a ≫ c = 𝟙 I := by unfold c; rw [←Category.assoc, IsIso.hom_inv_id]
    have hfc : f ≫ c = r.r ≫ u := by
      have hu' : u ≫ inv (a ≫ b) = u := by
        apply (cancel_mono (a ≫ b)).mp
        rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id, heq]
      unfold c
      rw [←Category.assoc, hb, Category.assoc, hu']
    have pi' : Projective I := by
      refine ⟨fun {E Y} g e _ => ⟨a ≫ Projective.factorThru (c ≫ g) e, ?_⟩⟩
      rw [Category.assoc, Projective.factorThru_comp, ←Category.assoc, hac, Category.id_comp]
    obtain ⟨r'⟩ := coker_retract u f a c r.i r.r ha hfc hac
    refine ⟨I, u, hu, hi, pi', hI, ?_, fun P g _ _ =>
      min_image_no_quot u (fun l h => by have := he l h; infer_instance) g⟩
    first
    | trivial
    | rename_i t ih
      have hq := hI.of_surjective ((ModuleCat.epi_iff_surjective (cokernel.π u)).mp inferInstance)
      obtain ⟨N, v, hmv, hin, hpn, _, hdv, _⟩ := ih _ hq r' hc
      rw [DominantDimensionAtLeast]
      exact ⟨N, v, hmv, hin, hpn, hdv⟩

variable (K : Type u) [Field K] [Algebra K A] [Module.Finite K A]

-- All dimensions below are over the original field. The simples need
-- not be absolutely simple.
lemma hom_finite {X Y : ModuleCat.{u} A} (hx : IsFiniteLength A X) (hy : IsFiniteLength A Y) :
    Module.Finite K (X ⟶ Y) := by
  let _ := Module.restrictScalars K A X
  let _ := Module.restrictScalars K A Y
  let _ := IsScalarTower.restrictScalars K A X
  let _ := IsScalarTower.restrictScalars K A Y
  have hx' := (isFiniteLength_iff_isNoetherian_isArtinian.mp hx).1
  have hy' := (isFiniteLength_iff_isNoetherian_isArtinian.mp hy).1
  have : Module.Finite A X := inferInstance
  have : Module.Finite A Y := inferInstance
  have : Module.Finite K X := Module.Finite.trans A X
  have : Module.Finite K Y := Module.Finite.trans A Y
  let f : (X ⟶ Y) →ₗ[K] (X →ₗ[K] Y) :=
    { toFun := fun g => g.hom.restrictScalars K
      map_add' := fun g h => rfl
      map_smul' := fun k g => rfl }
  exact Module.Finite.of_injective f (fun g h he => by
    ext x
    exact DFunLike.congr_fun he x)

lemma dim_add {U V W : Type u} [AddCommGroup U] [AddCommGroup V] [AddCommGroup W]
    [Module K U] [Module K V] [Module K W] [Module.Finite K V]
    (f : U →ₗ[K] V) (g : V →ₗ[K] W) (hf : Function.Injective f) (hg : Function.Surjective g)
    (h : ∀ y, g y = 0 ↔ ∃ x, f x = y) :
    (Module.finrank K V : ℚ) = Module.finrank K U + Module.finrank K W := by
  have hh : LinearMap.ker g = LinearMap.range f := by ext; exact h _
  have he := g.finrank_range_add_finrank_ker
  rw [hh, LinearMap.finrank_range_of_inj hf, LinearMap.range_eq_top.mpr hg,
    finrank_top, add_comm] at he
  exact_mod_cast he.symm

lemma hom_add {S : ShortComplex (ModuleCat.{u} A)} (he : S.ShortExact)
    (hf : IsFiniteLength A S.X₂) {P : ModuleCat.{u} A} (hp : IsFiniteLength A P)
    (hl : ∀ f : P ⟶ S.X₃, ∃ g : P ⟶ S.X₂, g ≫ S.g = f) :
    (Module.finrank K (P ⟶ S.X₂) : ℚ) = (Module.finrank K (P ⟶ S.X₁) : ℚ) + (Module.finrank K (P ⟶ S.X₃) : ℚ) := by
  have hm := he.mono_f
  have hd := hom_finite K hp hf
  apply dim_add K (Linear.rightComp K P S.f) (Linear.rightComp K P S.g)
  · exact fun _ _ h => (cancel_mono S.f).mp h
  · exact hl
  · intro y
    change y ≫ S.g = 0 ↔ ∃ x, x ≫ S.f = y
    exact ⟨fun h => ⟨_, he.exact.lift_f y h⟩, by
      rintro ⟨x, rfl⟩
      rw [Category.assoc, S.zero, comp_zero]⟩

lemma hom_add_op {S : ShortComplex (ModuleCat.{u} A)} (he : S.ShortExact)
    (hf : IsFiniteLength A S.X₂) {P : ModuleCat.{u} A} (hp : IsFiniteLength A P)
    (hl : ∀ f : S.X₁ ⟶ P, ∃ g : S.X₂ ⟶ P, S.f ≫ g = f) :
    (Module.finrank K (S.X₂ ⟶ P) : ℚ) = (Module.finrank K (S.X₃ ⟶ P) : ℚ) + (Module.finrank K (S.X₁ ⟶ P) : ℚ) := by
  have hm := he.epi_g
  have hd := hom_finite K hf hp
  apply dim_add K (Linear.leftComp K P S.g) (Linear.leftComp K P S.f)
  · exact fun _ _ h => (cancel_epi S.g).mp h
  · exact hl
  · intro y
    change S.f ≫ y = 0 ↔ ∃ x, S.g ≫ x = y
    exact ⟨fun h => ⟨_, he.exact.g_desc y h⟩, by
      rintro ⟨x, rfl⟩
      rw [← Category.assoc, S.zero, zero_comp]⟩

-- A finite filtration gives column coefficients valid for every projective source.
lemma add_entry {n : ℕ} (S : Fin n → ModuleCat.{u} A)
    (hs : ∀ M : ModuleCat.{u} A, Simple M → ∃! i : Fin n, Nonempty (S i ≅ M))
    {Y : Type u} [AddCommGroup Y] [Module A Y] (hy : IsFiniteLength A Y) :
    ∃ v : Fin n → ℚ, ∀ P : ModuleCat.{u} A, IsFiniteLength A P → Projective P →
      (Module.finrank K (P ⟶ (ModuleCat.of A Y)) : ℚ) = ∑ t, (Module.finrank K (P ⟶ (S t)) : ℚ) * v t := by
  induction hy with
  | @of_subsingleton Y _ _ hY =>
    refine ⟨0, fun P _ _ => ?_⟩
    have hz : IsZero (ModuleCat.of A Y) := ModuleCat.isZero_iff_subsingleton.mpr hY
    have : Subsingleton (P ⟶ ModuleCat.of A Y) := ⟨fun _ _ => hz.eq_of_tgt _ _⟩
    simp [Module.finrank_zero_of_subsingleton]
  | @of_simple_quotient Y _ _ N hN h ih =>
    obtain ⟨v, hv⟩ := ih
    obtain ⟨a, ⟨e⟩, _⟩ := hs _ (simple_iff_isSimpleModule.mpr hN)
    refine ⟨v + Pi.single a 1, fun P hp hpr => ?_⟩
    have he : (Module.finrank K (P ⟶ (ModuleCat.of A (Y ⧸ N))) : ℚ) = (Module.finrank K (P ⟶ (S a)) : ℚ) := by
      exact congrArg Nat.cast (Linear.homCongr K (Iso.refl P) e).finrank_eq.symm
    have h' : IsFiniteLength A Y := .of_simple_quotient (N := N) h
    change (Module.finrank K (P ⟶ (ModuleCat.of A Y)) : ℚ) = _
    have ep := (sub_seq N).epi_g
    have hq : (Module.finrank K (P ⟶ (ModuleCat.of A Y)) : ℚ) = (Module.finrank K (P ⟶ (ModuleCat.of A N)) : ℚ) +
        (Module.finrank K (P ⟶ (ModuleCat.of A (Y ⧸ N))) : ℚ) :=
      hom_add K (sub_seq N) h' hp (fun f => Projective.factors f _)
    rw [hq, he, hv P hp hpr]
    simp [Pi.single_apply, mul_add, Finset.sum_add_distrib]

-- A semisimple target gives a split filtration, so all sources work.
lemma sem_entry {n : ℕ} (S : Fin n → ModuleCat.{u} A)
    (hs : ∀ M : ModuleCat.{u} A, Simple M → ∃! i : Fin n, Nonempty (S i ≅ M))
    {Y : Type u} [AddCommGroup Y] [Module A Y] (hy : IsFiniteLength A Y)
    (hss : IsSemisimpleModule A Y) :
    ∃ v : Fin n → ℚ, ∀ P : ModuleCat.{u} A, IsFiniteLength A P →
      (Module.finrank K (P ⟶ (ModuleCat.of A Y)) : ℚ) = ∑ t, (Module.finrank K (P ⟶ (S t)) : ℚ) * v t := by
  induction hy with
  | @of_subsingleton Y _ _ hY =>
    refine ⟨0, fun P _ => ?_⟩
    have hz : IsZero (ModuleCat.of A Y) := ModuleCat.isZero_iff_subsingleton.mpr hY
    have : Subsingleton (P ⟶ ModuleCat.of A Y) := ⟨fun _ _ => hz.eq_of_tgt _ _⟩
    simp [Module.finrank_zero_of_subsingleton]
  | @of_simple_quotient Y _ _ N hN h ih =>
    obtain ⟨v, hv⟩ := ih (IsSemisimpleModule.of_injective N.subtype N.subtype_injective)
    obtain ⟨a, ⟨e⟩, _⟩ := hs _ (simple_iff_isSimpleModule.mpr hN)
    refine ⟨v + Pi.single a 1, fun P hp => ?_⟩
    have he : (Module.finrank K (P ⟶ (ModuleCat.of A (Y ⧸ N))) : ℚ) = (Module.finrank K (P ⟶ (S a)) : ℚ) :=
      congrArg Nat.cast (Linear.homCongr K (Iso.refl P) e).finrank_eq.symm
    have h' : IsFiniteLength A Y := .of_simple_quotient (N := N) h
    obtain ⟨Q, hQ⟩ := exists_isCompl N
    let t := Q.subtype.comp (N.quotientEquivOfIsCompl Q hQ).toLinearMap
    have ht : ModuleCat.ofHom t ≫ ModuleCat.ofHom N.mkQ = 𝟙 _ := by
      ext x
      exact (N.quotientEquivOfIsCompl Q hQ).symm_apply_apply (N.mkQ x)
    have hq : (Module.finrank K (P ⟶ (ModuleCat.of A Y)) : ℚ) = (Module.finrank K (P ⟶ (ModuleCat.of A N)) : ℚ) +
        (Module.finrank K (P ⟶ (ModuleCat.of A (Y ⧸ N))) : ℚ) := by
      apply hom_add K (sub_seq N) h' hp
      intro f
      refine ⟨f ≫ ModuleCat.ofHom t, ?_⟩
      change f ≫ ModuleCat.ofHom t ≫ ModuleCat.ofHom N.mkQ = f
      rw [ht, Category.comp_id]
    rw [hq, he, hv P hp]
    simp [Pi.single_apply, mul_add, Finset.sum_add_distrib]

-- Equality of dimensions detects exactly when every map lands in L.
lemma compare_hd {X Y : ModuleCat.{u} A} (hx : IsFiniteLength A X)
    (hy : IsFiniteLength A Y) (L : Submodule A Y) :
    (Module.finrank K (X ⟶ (ModuleCat.of A L)) : ℚ) = (Module.finrank K (X ⟶ Y) : ℚ) ↔
      ∀ (f : X ⟶ Y) (x : X), f.hom x ∈ L := by
  have hd := hom_finite K hx hy
  let i : ModuleCat.of A L ⟶ Y := ModuleCat.ofHom L.subtype
  have hm : Mono i := (ModuleCat.mono_iff_injective _).mpr L.subtype_injective
  let a := Linear.rightComp K X i
  have hi : Function.Injective a := fun _ _ e => (cancel_mono i).mp e
  have hiff : (Module.finrank K (X ⟶ (ModuleCat.of A L)) : ℚ) = (Module.finrank K (X ⟶ Y) : ℚ) ↔ Function.Surjective a := by
    rw [Nat.cast_inj, ← LinearMap.finrank_range_of_inj hi, ← LinearMap.range_eq_top]
    constructor
    · intro e
      by_contra he
      have ht := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr he)
      rw [finrank_top] at ht
      exact ht.ne e
    · intro e
      rw [e, finrank_top]
  rw [hiff]
  constructor
  · intro h f x
    obtain ⟨g, rfl⟩ := h f
    exact (g.hom x).property
  · intro h f
    exact ⟨ModuleCat.ofHom (f.hom.codRestrict L (h f)), rfl⟩

lemma small_target {Y : ModuleCat.{u} A} (hy : IsFiniteLength A Y) (hn : ¬IsZero Y) :
    ∃ L : Submodule A Y, L ≠ ⊤ ∧ IsSemisimpleModule A L ∧
      ∀ T : Submodule A Y, L < T → IsSemisimpleModule A T → T = ⊤ := by
  have hno := (isFiniteLength_iff_isNoetherian_isArtinian.mp hy).1
  suffices h : ∀ L : Submodule A Y, L ≠ ⊤ → IsSemisimpleModule A L →
      ∃ P : Submodule A Y, P ≠ ⊤ ∧ IsSemisimpleModule A P ∧
        ∀ T : Submodule A Y, P < T → IsSemisimpleModule A T → T = ⊤ by
    have nt : Nontrivial Y := by
      rcases subsingleton_or_nontrivial Y with hy' | hy'
      · exact False.elim (hn (ModuleCat.isZero_iff_subsingleton.mpr hy'))
      · exact hy'
    have hf := hy.of_injective (⊥ : Submodule A Y).subtype_injective
    have ha := (isFiniteLength_iff_isNoetherian_isArtinian.mp hf).2
    apply h ⊥ bot_ne_top
    rw [IsArtinian.isSemisimpleModule_iff_jacobson]
    exact Subsingleton.elim _ _
  intro L
  induction L using IsNoetherian.induction with
  | hgt L ih =>
    intro hne hss
    by_cases h : ∀ T : Submodule A Y, L < T → IsSemisimpleModule A T → T = ⊤
    · exact ⟨L, hne, hss,h⟩
    push Not at h
    obtain ⟨T, ht, hs, hne'⟩ := h
    exact ih T ht hne' hs

lemma lift_ext (f : M ⟶ I) [Mono f] [Injective I] {X : ModuleCat.{u} A} {k : ℕ}
    (h : ∀ e : Ext X M (k+2), e = 0) (e : Ext X (cokernel f) (k+1)) : e = 0 := by
  obtain ⟨b, hb⟩ := Ext.covariant_sequence_exact₃ X (seq_exact f) e
    (show k+1+1=k+2 from rfl) (h _)
  rw [← hb, Ext.eq_zero_of_injective b, Ext.zero_comp]

lemma extend_map {S : ShortComplex (ModuleCat.{u} A)} (he : S.ShortExact)
    {Y : ModuleCat.{u} A} (h : ∀ e : Ext S.X₃ Y 1, e = 0) (f : S.X₁ ⟶ Y) :
    ∃ g : S.X₂ ⟶ Y, S.f ≫ g = f := by
  obtain ⟨e, he⟩ := Ext.contravariant_sequence_exact₁ he Y (Ext.mk₀ f) (show 1+0=1 from rfl) (h _)
  obtain ⟨g, rfl⟩ := (Ext.mk₀_bijective _ _).surjective e
  rw [Ext.mk₀_comp_mk₀] at he
  exact ⟨g, (Ext.mk₀_bijective _ _).injective he⟩

lemma quotient_nonproj {d : ℕ} (f : M ⟶ I) [Mono f] [Injective I]
    (h : ¬DominantDimensionAtLeast d (cokernel f)) : ¬Projective (cokernel f) := by
  intro p
  apply h
  refine dom_of_injective_projective ?_ p d
  let s := (seq_exact f).splittingOfProjective
  have hs : s.s ≫ cokernel.π f = 𝟙 (cokernel f) := s.s_g
  refine ⟨fun {X Y} g u _ => ⟨Injective.factorThru (g ≫ s.s) u ≫ cokernel.π f, ?_⟩⟩
  rw [← Category.assoc, Injective.comp_factorThru, Category.assoc, hs, Category.comp_id]

-- A triangular pairing with nonzero diagonal needs at least as many
-- coordinates as there are indices.
lemma triangular_rank {n : ℕ} {α : Type} [Fintype α] [LinearOrder α]
    (v w : α → (Fin n ⊕ Fin n) → ℚ)
    (hdiag : ∀ i, ∑ t, v i t * w i t ≠ 0)
    (htri : ∀ i j, i < j → ∑ t, v i t * w j t = 0) : Fintype.card α ≤ 2*n := by
  let P : Matrix α (Fin n ⊕ Fin n) ℚ := Matrix.of v
  let Q : Matrix (Fin n ⊕ Fin n) α ℚ := Matrix.of (fun i j => w j i)
  have h : (P*Q).IsLowerTriangular := by
    intro i j hij
    exact htri i j hij
  have hu : IsUnit (P*Q) := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_of_isLowerTriangular _ h, isUnit_iff_ne_zero]
    exact Finset.prod_ne_zero_iff.mpr (fun i _ => hdiag i)
  have hx := (Matrix.rank_mul_le P Q).trans (min_le_left _ _)
  rw [Matrix.rank_of_isUnit _ hu] at hx
  simpa [two_mul] using hx.trans P.rank_le_card_width

lemma pd_up (f : M ⟶ I) [Mono f] [Projective I] {j : ℕ}
    (h : HasProjectiveDimensionLE M j) : HasProjectiveDimensionLE (cokernel f) (j+1) := by
  exact (seq_exact f).hasProjectiveDimensionLT_X₃ (j+1) h
    (hasProjectiveDimensionLT_of_ge I 1 _ (by omega))

lemma shift_lower (f : M ⟶ I) [Mono f] [Projective I] {j : ℕ}
    (h : ¬ HasProjectiveDimensionLT M (j+1)) :
    ¬ HasProjectiveDimensionLT (cokernel f) (j+2) :=
  fun hp => h (((seq_exact f).hasProjectiveDimensionLT_X₃_iff j inferInstance).mp hp)

-- At stage r retain the exact projective dimension, the Ext vanishing
-- needed for later comparisons, and the alternating row of Hom dimensions.
lemma one_stage {n d : ℕ} (S : Fin n → ModuleCat.{u} A)
    (h : IsHigherAuslanderOfDimension A d)
    (hfin : ∀ (M : ModuleCat.{u} A) (t : ℕ), IsFiniteLength A M →
      DominantDimensionAtLeast (t+1) M →
      ∃ (I : ModuleCat.{u} A) (f : M ⟶ I), Mono f ∧ Injective I ∧ Projective I ∧
        IsFiniteLength A I ∧ DominantDimensionAtLeast t (cokernel f) ∧
        ∀ (P : ModuleCat.{u} A) (g : cokernel f ⟶ P), Projective P → Epi g → IsZero P)
    (r : ℕ) (hr : r ≤ d) :
    ∃ X : ModuleCat.{u} A, IsFiniteLength A X ∧
      HasProjectiveDimensionLE X r ∧ (¬ HasProjectiveDimensionLT X r) ∧
      DominantDimensionAtLeast (d-r) X ∧ (¬ DominantDimensionAtLeast (d-r+1) X) ∧
      (0 < r → ∀ (P : ModuleCat.{u} A) (g : X ⟶ P), Projective P → Epi g → IsZero P) ∧
      (∀ (P : ModuleCat.{u} A) (m : ℕ), HasProjectiveDimensionLE P (r+m) →
        ∀ e : Ext P X (m+1), e = 0) ∧
      ∃ v : Fin n → ℚ, ∀ Y : ModuleCat.{u} A, IsFiniteLength A Y →
        (∀ (P : ModuleCat.{u} A), HasProjectiveDimensionLE P r → ∀ e : Ext P Y 1, e = 0) →
        ∀ w : Fin n → ℚ, (∀ P : ModuleCat.{u} A, IsFiniteLength A P → Projective P →
          (Module.finrank K (P ⟶ Y) : ℚ) = ∑ t, (Module.finrank K (P ⟶ (S t)) : ℚ) * w t) →
        (Module.finrank K (X ⟶ Y) : ℚ) = ∑ t, v t * w t := by
  induction r with
  | zero =>
    have hA := (isArtinianRing_iff_isFiniteLength A).mp (IsArtinianRing.of_finite K A)
    have hp : Projective (ModuleCat.of A A) := inferInstance
    refine ⟨ModuleCat.of A A, hA, (projective_iff_hasProjectiveDimensionLE_zero _).mp hp,
      ?_, h.2.2.2.1, h.2.2.2.2, by omega, ?_, (fun t => (Module.finrank K ((ModuleCat.of A A) ⟶ (S t)) : ℚ)), ?_⟩
    · intro hz
      exact h.2.2.2.2 (dom_of_zero ((hasProjectiveDimensionLT_zero_iff_isZero _).mp hz) _)
    · intro P m hm e
      rw [zero_add] at hm
      exact Ext.eq_zero_of_hasProjectiveDimensionLT e (m+1) le_rfl
    · exact fun Y _ _ w hw => hw _ hA hp
  | succ r ih =>
    obtain ⟨X, hf, hx, hx', hd, hd', _, horth, v, hv⟩ := ih (by omega)
    rw [show d-r = (d-(r+1))+1 by omega] at hd hd'
    obtain ⟨I, f, hm, hi, hp, hI, hc, hmin⟩ := hfin X _ hf hd
    have hc' : ¬ DominantDimensionAtLeast (d-(r+1)+1) (cokernel f) := by
      intro hh
      apply hd'
      rw [DominantDimensionAtLeast]
      exact ⟨I, f, hm, hi, hp, hh⟩
    have hpd := pd_up f hx
    refine ⟨cokernel f, hI.of_surjective ((ModuleCat.epi_iff_surjective (cokernel.π f)).mp
      inferInstance), hpd, ?_, hc, hc', fun _ => hmin, ?_, (fun t => (Module.finrank K (I ⟶ (S t)) : ℚ) - v t), ?_⟩
    · cases r with
      | zero => exact fun p => quotient_nonproj f hc' (projective_iff_hasProjectiveDimensionLT_one.mpr p)
      | succ r => exact shift_lower f hx'
    · intro P m hm'
      rw [show r+1+m = r+(m+1) by omega] at hm'
      exact lift_ext f (horth P (m+1) hm')
    · intro Y hY hy w hw
      have he : (Module.finrank K (I ⟶ Y) : ℚ) = (Module.finrank K (cokernel f ⟶ Y) : ℚ) + (Module.finrank K (X ⟶ Y) : ℚ) :=
        hom_add_op K (seq_exact f) hI hY (extend_map (seq_exact f) (hy _ hpd))
      have hy' : ∀ P : ModuleCat.{u} A, HasProjectiveDimensionLE P r →
          ∀ e : Ext P Y 1, e = 0 :=
        fun P hpr => hy P (hasProjectiveDimensionLT_of_ge P (r+1) (r+2) (by omega))
      simp only [sub_mul, Finset.sum_sub_distrib, ← hw I hI hp, ← hv Y hY hy' w hw]
      exact eq_sub_of_add_eq he.symm

-- A finite ordered version of the two-colour Ramsey argument.
lemma finite_dichotomy {D : Type} [LinearOrder D] (R : D → D → Prop)
    (a b : ℕ) (s : Finset D) (hs : 2^(a+b) ≤ s.card) :
    (∃ t : Finset D, t ⊆ s ∧ a ≤ t.card ∧ ∀ i ∈ t, ∀ j ∈ t, i < j → R i j) ∨
    (∃ t : Finset D, t ⊆ s ∧ b ≤ t.card ∧ ∀ i ∈ t, ∀ j ∈ t, i < j → ¬ R i j) := by
  classical
  induction a generalizing b s with
  | zero => exact Or.inl ⟨∅, by simp⟩
  | succ a iha =>
    induction b generalizing s with
    | zero => exact Or.inr ⟨∅, by simp⟩
    | succ b ihb =>
      have pos : 0 < s.card := lt_of_lt_of_le (by positivity) hs
      let z := s.min' (Finset.card_pos.mp pos)
      have hz : z ∈ s := Finset.min'_mem _ _
      let u := (s.erase z).filter (R z)
      let v := (s.erase z).filter (fun x => ¬R z x)
      have hc : u.card + v.card = s.card - 1 :=
        (Finset.card_filter_add_card_filter_not (s := s.erase z) (R z)).trans
          (Finset.card_erase_of_mem hz)
      have hu : u ⊆ s := (Finset.filter_subset _ _).trans (Finset.erase_subset _ _)
      have hv : v ⊆ s := (Finset.filter_subset _ _).trans (Finset.erase_subset _ _)
      have hzu : z ∉ u := fun e => (Finset.mem_erase.mp (Finset.mem_filter.mp e).1).1 rfl
      have hzv : z ∉ v := fun e => (Finset.mem_erase.mp (Finset.mem_filter.mp e).1).1 rfl
      by_cases h : 2^(a + b.succ) ≤ u.card
      · rcases iha _ u h with ⟨t, ht, hn, ht'⟩ | ⟨t, ht, hn, ht'⟩
        · left
          have hnz : z ∉ t := fun e => hzu (ht e)
          refine ⟨insert z t, Finset.insert_subset hz (ht.trans hu), by
            rw [Finset.card_insert_of_notMem hnz]; omega, ?_⟩
          intro i hi j hj hij
          rcases Finset.mem_insert.mp hj with rfl | hj
          · exact False.elim ((not_lt_of_ge (s.min'_le i
              (Finset.insert_subset hz (ht.trans hu) hi))) hij)
          rcases Finset.mem_insert.mp hi with rfl | hi
          · exact (Finset.mem_filter.mp (ht hj)).2
          exact ht' i hi j hj hij
        · exact Or.inr ⟨t, ht.trans hu, hn, ht'⟩
      · have h' : 2^(a.succ + b) ≤ v.card := by
          rw [show a.succ+b.succ = (a+b.succ)+1 by omega, pow_succ] at hs
          rw [show a.succ+b = a+b.succ by omega]
          omega
        rcases ihb v h' with ⟨t, ht, hn, ht'⟩ | ⟨t, ht, hn, ht'⟩
        · exact Or.inl ⟨t, ht.trans hv, hn, ht'⟩
        · right
          have hnz : z ∉ t := fun e => hzv (ht e)
          refine ⟨insert z t, Finset.insert_subset hz (ht.trans hv), by
            rw [Finset.card_insert_of_notMem hnz]; omega, ?_⟩
          intro i hi j hj hij
          rcases Finset.mem_insert.mp hj with rfl | hj
          · exact False.elim ((not_lt_of_ge (s.min'_le i
              (Finset.insert_subset hz (ht.trans hv) hi))) hij)
          rcases Finset.mem_insert.mp hi with rfl | hi
          · exact (Finset.mem_filter.mp (ht hj)).2
          exact ht' i hi j hj hij

-- Subtract Hom into the selected semisimple submodule from Hom into the
-- whole target. On and above the diagonal this difference pairs two
-- vectors with 2n coordinates. A large zero triangle contradicts rank.
-- In the other case use the common simple quotient support and H2.
set_option maxHeartbeats 1400000 in
lemma combine_estimates (K : Type u) [Field K] [Algebra K A] [Module.Finite K A]
    {n d : ℕ} (S : Fin n → ModuleCat.{u} A)
    (hs : ∀ M : ModuleCat.{u} A, Simple M → ∃! i : Fin n, Nonempty (S i ≅ M))
    (h : IsHigherAuslanderOfDimension A d)
    (hfin : ∀ (M : ModuleCat.{u} A) (t : ℕ), IsFiniteLength A M →
    DominantDimensionAtLeast (t+1) M →
    ∃ (I : ModuleCat.{u} A) (f : M ⟶ I), Mono f ∧ Injective I ∧ Projective I ∧
      IsFiniteLength A I ∧ DominantDimensionAtLeast t (cokernel f) ∧
      ∀ (P : ModuleCat.{u} A) (g : cokernel f ⟶ P), Projective P → Epi g → IsZero P)
    (hlocal : ∀ (r : Fin n → ℕ) (X : Fin n → ModuleCat.{u} A)
      (L : ∀ i, Submodule A (X i)), StrictMono r →
    (∀ i, 0 < r i ∧ r i ≤ d ∧ IsFiniteLength A (X i) ∧
      HasProjectiveDimensionLE (X i) (r i) ∧ ¬ HasProjectiveDimensionLT (X i) (r i) ∧
      DominantDimensionAtLeast (d-r i) (X i) ∧
      (∀ (P : ModuleCat.{u} A) (g : X i ⟶ P), Projective P → Epi g → IsZero P) ∧
      (∀ P : ModuleCat.{u} A, HasProjectiveDimensionLE P (r i) →
        ∀ e : Ext P (X i) 1, e = 0) ∧
      L i ≠ ⊤ ∧ IsSemisimpleModule A (L i) ∧
      ∀ T : Submodule A (X i), L i < T → IsSemisimpleModule A T → T = ⊤) →
    (∀ i j k, Nontrivial (X i ⟶ S k) ↔ Nontrivial (X j ⟶ S k)) →
    ∃ i j, i < j ∧ ∀ (P : ModuleCat.{u} A), IsFiniteLength A P →
      Projective P → Injective P → ∀ (u : X i ⟶ P) (v : P ⟶ X j) (x : X i),
      (u ≫ v).hom x ∈ L j) :
    d ≤ 2^n * 2^((2*n+1)+n) := by
  classical
  let r : Fin d → ℕ := fun i => i.val + 1
  have hsm : StrictMono r := fun i j h => Nat.succ_lt_succ h
  have hr : ∀ i, r i ≤ d := fun i => i.isLt
  have hp : ∀ i, 0 < r i := fun _ => Nat.succ_pos _
  choose X hf hu hl hd hn hpi ho v hv using
    fun i : Fin d => one_stage K S h hfin (r i) (hr i)
  have hne : ∀ i, ¬ IsZero (X i) := fun i hz => hn i (dom_of_zero hz _)
  choose L hL hss hmax using fun i => small_target (hf i) (hne i)
  choose w hw using fun i => add_entry K S hs (hf i)
  choose c hc using fun i =>
    sem_entry K S hs ((hf i).of_injective (L i).subtype_injective) (hss i)
  let R := fun i j : Fin d => ∀ (f : X i ⟶ X j) (x : X i), f.hom x ∈ L j
  let V : Fin d → Fin n ⊕ Fin n → ℚ := fun i =>
    Sum.elim (v i) (fun t => -(Module.finrank K ((X i) ⟶ (S t)) : ℚ))
  let W : Fin d → Fin n ⊕ Fin n → ℚ := fun i => Sum.elim (w i) (c i)
  have hh : ∀ i j, i ≤ j → ((∑ t, V i t * W j t) = 0 ↔ R i j) := by
    intro i j hij
    have hor : ∀ P : ModuleCat.{u} A, HasProjectiveDimensionLE P (r i) →
        ∀ e : Ext P (X j) 1, e = 0 := by
      intro P hP
      exact ho j P 0 (hasProjectiveDimensionLT_of_ge P (r i+1) (r j+1)
        (Nat.succ_le_succ (hsm.monotone hij)))
    have he := hv i (X j) (hf j) hor (w j) (hw j)
    have he' := hc j (X i) (hf i)
    rw [Fintype.sum_sum_type]
    simp only [V, W, Sum.elim_inl, Sum.elim_inr, neg_mul, Finset.sum_neg_distrib, ← he, ← he']
    rw [← sub_eq_add_neg, sub_eq_zero, eq_comm]
    exact compare_hd K (hf i) (hf j) (L j)
  let p : Fin d → Set (Fin n) := fun i =>
    {k | Nontrivial (X i ⟶ S k)}
  by_contra! big
  have hsize : (Finset.univ : Finset (Set (Fin n))).card *
      2^((2*n+1)+n) < (Finset.univ : Finset (Fin d)).card := by simpa using big
  obtain ⟨z, _, hz⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (f := p) (fun _ _ => Finset.mem_univ _) hsize
  rcases finite_dichotomy R (2*n+1) n _ hz.le with
    ⟨s, _, hlarge, good⟩ | ⟨s, hsub, hlarge, bad⟩
  · have tri := triangular_rank (fun i : s => V i) (fun i : s => W i)
      (fun i h0 => hL i (Submodule.eq_top_iff'.mpr ((hh i i le_rfl).mp h0 (𝟙 _) )))
      (fun i j hij => (hh i j (le_of_lt hij)).mpr
        (good i i.property j j.property hij))
    rw [Fintype.card_coe] at tri
    omega
  · obtain ⟨t, ht, hcard⟩ := Finset.exists_subset_card_eq hlarge
    let f := t.orderEmbOfFin hcard
    have hm_mem : ∀ i, f i ∈ s := fun i => ht (t.orderEmbOfFin_mem hcard i)
    have he : ∀ i, p (f i) = z := fun i => (Finset.mem_filter.mp (hsub (hm_mem i))).2
    have hpatt : ∀ i j k, Nontrivial (X (f i) ⟶ S k) ↔ Nontrivial (X (f j) ⟶ S k) := by
      intro i j k
      exact Set.ext_iff.mp ((he i).trans (he j).symm) k
    obtain ⟨i, j, hij, hall⟩ := hlocal (r ∘ f) (X ∘ f) (fun i => L (f i))
      (hsm.comp f.strictMono) (fun i => ⟨hp _, hr _, hf _, hu _, hl _, hd _,
        hpi _ (hp _), (fun P hP => ho _ P 0 hP), hL _, hss _, hmax _⟩) hpatt
    have ltij := hsm (f.strictMono hij)
    have hr' : r (f i) < d := lt_of_lt_of_le ltij (hr (f j))
    have hstep := hd (f i)
    rw [show d-r (f i) = d-r (f i)-1+1 by omega] at hstep
    obtain ⟨P,u,hm,hi,hp',hfp,_⟩ := hfin _ _ (hf (f i)) hstep
    have hpd := pd_up u (hu (f i))
    have hpj : HasProjectiveDimensionLE (cokernel u) (r (f j)) :=
      hasProjectiveDimensionLT_of_ge _ (r (f i)+2) (r (f j)+1)
        (Nat.succ_le_succ ltij)
    apply bad (f i) (hm_mem i) (f j) (hm_mem j) (f.strictMono hij)
    intro g x
    obtain ⟨v, hv⟩ := extend_map (seq_exact u) (ho (f j) _ 0 hpj) g
    change u ≫ v = g at hv
    rw [← hv]
    exact hall P hfp hp' hi u v x

-- The boundary cases n = 0 and n = 1 follow from a comparison between
-- a maximal projective dimension simple and a simple left ideal.
lemma pd_finite {m : ℕ} (h : ∀ S : ModuleCat.{u} A, Simple S → HasProjectiveDimensionLT S m)
    {X : Type u} [AddCommGroup X] [Module A X] (hx : IsFiniteLength A X) :
    HasProjectiveDimensionLT (ModuleCat.of A X) m := by
  induction hx with
  | @of_subsingleton X _ _ h0 =>
    have := (hasProjectiveDimensionLT_zero_iff_isZero (ModuleCat.of A X)).mpr
      (ModuleCat.isZero_iff_subsingleton.mpr h0)
    exact hasProjectiveDimensionLT_of_ge _ 0 m (Nat.zero_le m)
  | @of_simple_quotient X _ _ N hs _ ih =>
    exact (sub_seq N).hasProjectiveDimensionLT_X₂ m ih
      (h _ (simple_iff_isSimpleModule.mpr hs))

-- Baer’s criterion turns the cyclic Ext test into injectivity.
lemma inj_by_test (h : ∀ J : Ideal A, ∀ e : Ext (ModuleCat.of A (A ⧸ J)) M 1, e = 0) :
    Injective M := by
  apply (Module.injective_iff_injective_object A M).mp
  apply Module.Baer.injective
  intro J g
  obtain ⟨b, hb⟩ := Ext.contravariant_sequence_exact₁ (sub_seq J) M
    (Ext.mk₀ (ModuleCat.ofHom g)) (show 1 + 0 = 1 from rfl) (h J _)
  obtain ⟨l, rfl⟩ := (Ext.mk₀_bijective _ _).surjective b
  rw [Ext.mk₀_comp_mk₀] at hb
  have he := (Ext.mk₀_bijective _ _).injective hb
  refine ⟨l.hom, fun x hx => ?_⟩
  exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom he) ⟨x, hx⟩

lemma extend_pi {k : ℕ} (hd : DominantDimensionAtLeast (k+1) M)
    (h : ∀ J : Ideal A, ∀ e : Ext (ModuleCat.of A (A ⧸ J)) M (k+1), e = 0) :
    DominantDimensionAtLeast (k+2) M := by
  induction k generalizing M with
  | zero =>
    have hi : Injective M := inj_by_test h
    rw [DominantDimensionAtLeast] at hd
    obtain ⟨I, f, hm, he, hp, _⟩ := hd
    have p : Projective M := by
      obtain ⟨r, hr⟩ := Injective.factors (𝟙 M) f
      refine ⟨fun {E X} g e _ => ⟨f ≫ Projective.factorThru (r ≫ g) e, ?_⟩⟩
      rw [Category.assoc, Projective.factorThru_comp, ←Category.assoc, hr, Category.id_comp]
    exact dom_of_injective_projective hi p _
  | succ k ih =>
    rw [DominantDimensionAtLeast] at hd ⊢
    obtain ⟨I, f, hm, he, hp, ht⟩ := hd
    exact ⟨I, f, hm, he, hp, ih ht (fun J => lift_ext f (h J))⟩

-- If all simples had smaller dimension, dimension shifting would extend
-- the given projective-injective prefix by one more term.
lemma top_simple {d : ℕ} (ha : IsFiniteLength A A)
    (h : IsHigherAuslanderOfDimension A d) :
    ∃ S : ModuleCat.{u} A, Simple S ∧ ¬ HasProjectiveDimensionLT S d := by
  by_contra! hs
  obtain ⟨hd, _, _, hdom, hn⟩ := h
  cases d with
  | zero => omega
  | succ d =>
    apply hn
    apply extend_pi hdom
    intro J
    have hJ := pd_finite hs (ha.of_surjective J.mkQ_surjective)
    exact fun e => Ext.eq_zero_of_hasProjectiveDimensionLT e (d+1) (le_refl _)

lemma smaller_simple {d : ℕ} (ha : IsFiniteLength A A)
    (h : IsHigherAuslanderOfDimension A d) :
    ∃ S : ModuleCat.{u} A, Simple S ∧ HasProjectiveDimensionLT S d := by
  have hn : Nontrivial A := by
    rcases subsingleton_or_nontrivial A with h0 | h1
    · exact False.elim (h.2.2.2.2 (dom_of_zero (ModuleCat.isZero_iff_subsingleton.mpr h0) _))
    · exact h1
  have hart := (isFiniteLength_iff_isNoetherian_isArtinian.mp ha).2
  obtain ⟨J, hJ⟩ := IsAtomic.exists_atom (Submodule A A)
  refine ⟨ModuleCat.of A J, simple_iff_isSimpleModule.mpr (isSimpleModule_iff_isAtom.mpr hJ), ?_⟩
  have p : Projective (ModuleCat.of A A) := inferInstance
  have hp := projective_iff_hasProjectiveDimensionLT_one.mp p
  exact (sub_seq J).hasProjectiveDimensionLT_X₁ d
    (hasProjectiveDimensionLT_of_ge (ModuleCat.of A A) 1 d (by have := h.1; omega))
    (h.2.1 _)

lemma at_least_two {d n : ℕ} (ha : IsFiniteLength A A)
    (h : IsHigherAuslanderOfDimension A d) (hc : HasSimpleCount A n) : 2 ≤ n := by
  obtain ⟨T, _, he⟩ := hc
  obtain ⟨S, hs, htop⟩ := top_simple ha h
  obtain ⟨U, hu, hlow⟩ := smaller_simple ha h
  obtain ⟨i, ⟨ei⟩, _⟩ := he S hs
  obtain ⟨j, ⟨ej⟩, _⟩ := he U hu
  have hij : i ≠ j := by
    rintro rfl
    exact htop (hasProjectiveDimensionLT_of_iso (ej.symm.trans ei) d)
  omega

end

-- Descent to small algebras. First compare homological dimensions
-- under restriction of scalars along a free central basis.
section

variable {A : Type u} [Ring A] {B : Type} [Ring B] (f : B →+* A)

variable {ι : Type u} (e : Module.Basis ι B ((ModuleCat.restrictScalars f).obj (ModuleCat.of A A)))
variable {M I : ModuleCat.{u} A}
-- A noninjective regular module forces the dimension to reach the length of its prefix.
lemma last_pd {r t : ℕ} (hr : ¬ HasProjectiveDimensionLT M (r+1))
    (h : DominantDimensionAtLeast t M) :
    ∃ N : ModuleCat.{u} A, ¬ HasProjectiveDimensionLT N (r+1+t) := by
  induction t generalizing M r with
  | zero => exact ⟨M,hr⟩
  | succ t ih =>
    rw [DominantDimensionAtLeast] at h
    obtain ⟨J,q,hm,hi,hp,hq⟩ := h
    rw [show r+1+t.succ = (r+1)+1+t by omega]
    exact ih (shift_lower q hr) hq

lemma force_pd {t : ℕ} (hi : ¬Injective (ModuleCat.of A A))
    (h : DominantDimensionAtLeast (t+1) (ModuleCat.of A A)) :
    ∃ N : ModuleCat.{u} A, ¬ HasProjectiveDimensionLT N (t+1) := by
  rw [DominantDimensionAtLeast] at h
  obtain ⟨J,q,hm,hj,hp,hq⟩ := h
  have hn : ¬ HasProjectiveDimensionLT (cokernel q) 1 := by
    intro hd
    have := projective_iff_hasProjectiveDimensionLT_one.mpr hd
    let s := (seq_exact q).splittingOfProjective
    exact hi (Retract.injective (show Retract (ModuleCat.of A A) J from ⟨q,s.r,s.f_r⟩))
  rw [show t+1 = 0+1+t by omega]
  exact last_pd hn hq

lemma higher_from_prefix {d : ℕ} (hd : 2 ≤ d) (hi : ¬Injective (ModuleCat.of A A))
    (hg : ∀ M : ModuleCat.{u} A, HasProjectiveDimensionLE M d)
    (h : DominantDimensionAtLeast d (ModuleCat.of A A)) : IsHigherAuslanderOfDimension A d := by
  refine ⟨hd,hg,?_,h,fun hm => ?_⟩
  · cases d with
    | zero => omega
    | succ t => exact force_pd hi h
  · obtain ⟨N,hN⟩ := force_pd hi hm
    exact hN (hg N)
-- Restriction is exact even for the noncommutative rings here.
lemma pd_restrict_exact {S : ShortComplex (ModuleCat.{u} A)} (h : S.ShortExact) :
    (S.map (ModuleCat.restrictScalars f)).ShortExact := by
  refine ShortComplex.ShortExact.mk ?_ (mono_f := ?_) (epi_g := ?_)
  · exact (ShortComplex.moduleCat_exact_iff _).mpr ((ShortComplex.moduleCat_exact_iff S).mp h.exact)
  · exact (ModuleCat.mono_iff_injective _).mpr ((ModuleCat.mono_iff_injective S.f).mp h.mono_f)
  · exact (ModuleCat.epi_iff_surjective _).mpr ((ModuleCat.epi_iff_surjective S.g).mp h.epi_g)

-- Coinduction preserves epimorphisms when A is projective over B.
lemma pd_restrict_proj (hp : Projective ((ModuleCat.restrictScalars f).obj (ModuleCat.of A A)))
    (P : ModuleCat.{u} A) (h : Projective P) :
    Projective ((ModuleCat.restrictScalars f).obj P) := by
  have hpres : (ModuleCat.coextendScalars.{0,u,u} f).PreservesEpimorphisms := by
    constructor
    intro X Y p he
    apply (ModuleCat.epi_iff_surjective _).mpr
    intro y
    obtain ⟨x,hx⟩ := Projective.factors
      (ModuleCat.ofHom (show ((ModuleCat.restrictScalars f).obj (ModuleCat.of A A)) →ₗ[B] Y from y)) p
    exact ⟨x.hom, congrArg ModuleCat.Hom.hom hx⟩
  exact (ModuleCat.restrictCoextendScalarsAdj.{u,0,u} f).map_projective _ h

lemma pd_restrict (hp : Projective ((ModuleCat.restrictScalars f).obj (ModuleCat.of A A)))
    (X : ModuleCat.{u} A) (d : ℕ) (h : HasProjectiveDimensionLE X d) :
    HasProjectiveDimensionLE ((ModuleCat.restrictScalars f).obj X) d := by
  induction d generalizing X with
  | zero =>
    exact projective_iff_hasProjectiveDimensionLT_one.mp
      (pd_restrict_proj f hp X (projective_iff_hasProjectiveDimensionLT_one.mpr h))
  | succ d ih =>
    have he := ShortComplex.ShortExact.mk (ShortComplex.exact_kernel (Projective.π X))
    have he' := pd_restrict_exact f he
    exact (he'.hasProjectiveDimensionLT_X₃_iff d (pd_restrict_proj f hp _ inferInstance)).mpr
      (ih _ ((he.hasProjectiveDimensionLT_X₃_iff d inferInstance).mp h))

lemma lift_projective {P : ModuleCat.{0} B} (hp : Projective P) :
    Projective ((ModuleCat.uliftFunctor.{u,0} B).obj P) := by
  have hm : Module.Projective B (ULift.{u} P) :=
    Module.Projective.of_equiv (ULift.moduleEquiv (R := B) (M := P)).symm
  exact ModuleCat.projective_of_categoryTheory_projective (ModuleCat.of B (ULift.{u} P))

lemma unlift_projective {P : ModuleCat.{0} B}
    (hp : Projective ((ModuleCat.uliftFunctor.{u,0} B).obj P)) : Projective P := by
  have hm : Module.Projective B (ULift.{u} P) :=
    ModuleCat.projective_of_module_projective ((ModuleCat.uliftFunctor.{u,0} B).obj P)
  have hn : Module.Projective B P := Module.Projective.of_ulift.{u}
  exact ModuleCat.projective_of_categoryTheory_projective P

lemma unlift_pd (X : ModuleCat.{0} B) (d : ℕ)
    (h : HasProjectiveDimensionLE ((ModuleCat.uliftFunctor.{u,0} B).obj X) d) :
    HasProjectiveDimensionLE X d := by
  induction d generalizing X with
  | zero =>
    exact projective_iff_hasProjectiveDimensionLT_one.mp
      (unlift_projective (projective_iff_hasProjectiveDimensionLT_one.mpr h))
  | succ d ih =>
    have he := ShortComplex.ShortExact.mk (ShortComplex.exact_kernel (Projective.π X))
    have he' := he.map_of_exact (ModuleCat.uliftFunctor.{u,0} B)
    exact (he.hasProjectiveDimensionLT_X₃_iff d inferInstance).mpr
      (ih _ ((he'.hasProjectiveDimensionLT_X₃_iff d (lift_projective inferInstance)).mp h))

-- A bimodule projection onto B splits the evaluation map on coinduced modules.
lemma retraction_coinduce (p : ((ModuleCat.restrictScalars f).obj (ModuleCat.of A A)) →ₗ[B] B)
    (hp : p (1 : A) = 1) (hr : ∀ a : A, ∀ b : B, p (a * f b) = p a * b)
    (X : ModuleCat.{u} B) :
    Nonempty (Retract X ((ModuleCat.restrictScalars f).obj
      ((ModuleCat.coextendScalars.{0,u,u} f).obj X))) := by
  let i : X →ₗ[B] ((ModuleCat.restrictScalars f).obj ((ModuleCat.coextendScalars.{0,u,u} f).obj X)) :=
    { toFun := fun x => (LinearMap.toSpanSingleton B X x).comp p
      map_add' := by intro x y; apply LinearMap.ext; intro a; exact smul_add (p a) x y
      map_smul' := by
        intro b x
        apply LinearMap.ext
        intro a
        change p a • b • x = p ((show A from a) * f b) • x
        rw [hr, mul_smul] }
  let r : ((ModuleCat.restrictScalars f).obj ((ModuleCat.coextendScalars.{0,u,u} f).obj X)) →ₗ[B] X :=
    { toFun := fun g => (show ((ModuleCat.restrictScalars f).obj (ModuleCat.of A A)) →ₗ[B] X from g) (1 : A)
      map_add' := by intro x y; rfl
      map_smul' := by
        intro b g
        change ((ModuleCat.restrictScalars f).obj (ModuleCat.of A A)) →ₗ[B] X at g
        change g ((1:A) * f b) = b • g (1 : A)
        have ht := g.map_smul b (1 : A)
        change g (f b * (1:A)) = b • g (1 : A) at ht
        rw [one_mul, ← ht, mul_one] }
  refine ⟨⟨ModuleCat.ofHom (Y := ((ModuleCat.restrictScalars f).obj ((ModuleCat.coextendScalars.{0,u,u} f).obj X))) i, ModuleCat.ofHom (X := ((ModuleCat.restrictScalars f).obj ((ModuleCat.coextendScalars.{0,u,u} f).obj X))) r, ?_⟩⟩
  ext x
  change p (1 : A) • x = x
  rw [hp, one_smul]

-- Every coordinate of a central basis is also right B-linear.
lemma basis_right (hc : ∀ i, ∀ a : A, (show A from e i) * a = a * (show A from e i)) (i : ι) (a : A) (b : B) :
    e.coord i (a * f b) = e.coord i a * b := by
  classical
  let m : ((ModuleCat.restrictScalars f).obj (ModuleCat.of A A)) →ₗ[B]
      ((ModuleCat.restrictScalars f).obj (ModuleCat.of A A)) :=
    { toFun := fun x => (show A from x) * f b
      map_add' := fun x y => add_mul (show A from x) (show A from y) _
      map_smul' := fun c x => mul_assoc (f c) (show A from x) (f b) }
  have he : (e.coord i).comp m = (LinearMap.toSpanSingleton B B b).comp (e.coord i) := by
    apply e.ext
    intro j
    have hmb : m (e j) = b • e j := hc j (f b)
    rw [LinearMap.comp_apply, LinearMap.comp_apply, hmb, map_smul, Module.Basis.coord_apply,
      Module.Basis.repr_self_apply]
    split <;> simp
  exact DFunLike.congr_fun he a

-- A relation over A between elements of a left ideal of B splits into
-- relations over B. Apply the B-linear map to each and regroup.
lemma res_relation {X : ModuleCat.{u} A} (hc : ∀ i, ∀ a : A, (show A from e i) * a = a * (show A from e i))
    (I : Ideal B) (g : I →ₗ[B] ((ModuleCat.restrictScalars f).obj X))
    (s : Finset I) (a : I → A) (h : ∑ x ∈ s, a x * f x.val = 0) :
    ∑ x ∈ s, a x • (show X from g x) = 0 := by
  classical
  let t := s.biUnion (fun x => (e.repr (a x)).support)
  have hcoord : ∀ i, ∑ x ∈ s, (e.coord i (a x)) • x = (0 : I) := by
    intro i
    apply Subtype.ext
    rw [Submodule.coe_sum]
    have ht := congrArg (fun z : A => e.coord i z) h
    let p : A →+ B := (e.coord i).toAddMonoidHom
    change p (∑ x ∈ s, a x * f x.val) = p 0 at ht
    rw [map_zero, map_sum] at ht
    exact Eq.trans (Finset.sum_congr rfl fun x _ => (basis_right f e hc i (a x) x.val).symm) ht
  have hx : ∀ x ∈ s, ∑ i ∈ t, (show A from e i) * f (e.coord i (a x)) = a x := by
    intro x hx
    have ht := e.linearCombination_repr (a x)
    rw [Finsupp.linearCombination_apply, Finsupp.sum_of_support_subset _
      (show (e.repr (a x)).support ⊆ t from fun i hi => Finset.mem_biUnion.mpr ⟨x,hx,hi⟩)
      _ (fun i _ => zero_smul B (e i))] at ht
    exact Eq.trans (Finset.sum_congr rfl fun i _ => hc i _) ht
  calc
    _ = ∑ x ∈ s, ∑ i ∈ t, (show A from e i) • (show X from g (e.coord i (a x) • x)) := by
      refine Finset.sum_congr rfl fun x hx' => ?_
      conv => lhs; rw [← hx x hx', Finset.sum_smul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mul_smul, map_smul]
      rfl
    _ = 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [← Finset.smul_sum]
      have hz := congrArg g (hcoord i)
      rw [map_zero, map_sum] at hz
      have h0 : ∀ a : A, a • (0 : X) = 0 := fun a => smul_zero a
      exact (congrArg (fun z : X => (show A from e i) • z) hz).trans (h0 (e i))

-- Apply Baer’s criterion after extending the map to the ideal generated in A.
lemma res_injective (hc : ∀ i, ∀ a : A, (show A from e i) * a = a * (show A from e i))
    {X : ModuleCat.{u} A} (hi : Injective X) : Injective ((ModuleCat.restrictScalars f).obj X) := by
  apply (Module.injective_iff_injective_object B ((ModuleCat.restrictScalars f).obj X)).mp
  apply Module.Baer.injective
  intro I g
  let v := Finsupp.linearCombination A (fun x : I => f x.val)
  let w := Finsupp.linearCombination A (fun x : I => (show X from g x))
  have h : LinearMap.ker v ≤ LinearMap.ker w := by
    intro l hl
    exact res_relation f e hc I g l.support l hl
  let r := (LinearMap.ker v).liftQ w h
  have hX := (Module.injective_iff_injective_object A X).mpr hi
  obtain ⟨z,hz⟩ := Module.Injective.out v.range.subtype v.range.subtype_injective
    (r.comp v.quotKerEquivRange.symm.toLinearMap)
  let b : B →ₗ[B] ((ModuleCat.restrictScalars f).obj X) :=
    { toFun := fun u => z (f u)
      map_add' := by intro x y; rw [map_add, map_add]; rfl
      map_smul' := by
        intro x y
        change z (f (x*y)) = f x • z (f y)
        rw [map_mul, ← smul_eq_mul, map_smul] }
  refine ⟨b, fun x hx => ?_⟩
  let l := Finsupp.single (⟨x,hx⟩ : I) (1 : A)
  have h' := hz ⟨v l, LinearMap.mem_range_self v l⟩
  change z (v l) = r (v.quotKerEquivRange.symm ⟨v l,_⟩) at h'
  rw [LinearMap.quotKerEquivRange_symm_apply_image] at h'
  change z (v l) = w l at h'
  simp only [v, w, l, Finsupp.linearCombination_single, one_smul] at h'
  exact h'.trans ((Finsupp.linearCombination_single A (v := fun y : I => (show X from g y)) 1 ⟨x,hx⟩).trans (one_smul A _))

lemma up_inj {M : ModuleCat.{0} B} (h : Injective M) :
    Injective ((ModuleCat.uliftFunctor.{u,0} B).obj M) := by
  have hb := Module.Baer.of_injective ((Module.injective_iff_injective_object B M).mpr h)
  apply (Module.injective_iff_injective_object B (ULift.{u} M)).mp
  apply Module.Baer.injective
  intro I g
  obtain ⟨d,hd⟩ := hb I (ULift.moduleEquiv.toLinearMap.comp g)
  exact ⟨ULift.moduleEquiv.symm.toLinearMap.comp d, fun x hx => congrArg ULift.up (hd x hx)⟩

lemma third_retraction {C D : ShortComplex (ModuleCat.{u} B)}
    (h : C.ShortExact) (h' : D.ShortExact)
    (i : C.X₁ ⟶ D.X₁) (p : D.X₁ ⟶ C.X₁) (a : C.X₂ ⟶ D.X₂) (b : D.X₂ ⟶ C.X₂)
    (ha : C.f ≫ a = i ≫ D.f) (hb : D.f ≫ b = p ≫ C.f) (hab : a ≫ b = 𝟙 _) :
    Nonempty (Retract C.X₃ D.X₃) := by
  have := h.epi_g
  have := h'.epi_g
  have hx : C.f ≫ a ≫ D.g = 0 := by rw [← Category.assoc, ha, Category.assoc, D.zero, comp_zero]
  have hy : D.f ≫ b ≫ C.g = 0 := by rw [← Category.assoc, hb, Category.assoc, C.zero, comp_zero]
  refine ⟨⟨h.exact.desc _ hx, h'.exact.desc _ hy, ?_⟩⟩
  apply (cancel_epi C.g).mp
  rw [← Category.assoc, h.exact.g_desc, Category.assoc, h'.exact.g_desc,
    ← Category.assoc, hab, Category.id_comp, Category.comp_id]

-- Compare the small minimal envelope and the restricted large witness
-- after lifting the small modules into the same category.
lemma restrict_dom (hc : ∀ i, ∀ a : A, (show A from e i) * a = a * (show A from e i))
    (henv : ∀ M : ModuleCat.{0} B, IsFiniteLength B M →
      ∃ (I : ModuleCat.{0} B) (f : M ⟶ I), Mono f ∧ Injective I ∧
        IsFiniteLength B I ∧ ∀ e : I ⟶ I, f ≫ e = f → IsIso e)
    {M : ModuleCat.{0} B} (hf : IsFiniteLength B M) {X : ModuleCat.{u} A}
    (r : Retract ((ModuleCat.uliftFunctor.{u,0} B).obj M) ((ModuleCat.restrictScalars f).obj X))
    {d : ℕ} (hd : DominantDimensionAtLeast d X) : DominantDimensionAtLeast d M := by
  let U := ModuleCat.uliftFunctor.{u,0} B
  let R := ModuleCat.restrictScalars.{u} f
  induction d generalizing M X with
  | zero => trivial
  | succ d ih =>
    rw [DominantDimensionAtLeast] at hd ⊢
    obtain ⟨J, l, hm, hj, hp, hc'⟩ := hd
    obtain ⟨I, u, hu, hi, hI, he⟩ := henv M hf
    have s := (ShortComplex.ShortExact.mk (ShortComplex.exact_cokernel u)).map_of_exact U
    have t := pd_restrict_exact f (ShortComplex.ShortExact.mk (ShortComplex.exact_cokernel l))
    have h₁ : Mono (U.map u) := s.mono_f
    have h₂ : Mono (R.map l) := t.mono_f
    have h₃ : Injective (U.obj I) := up_inj hi
    have h₄ : Injective (R.obj J) := res_injective f e hc hj
    have h₅ : Projective (R.obj J) := pd_restrict_proj f (ModuleCat.projective_of_free e) J hp
    obtain ⟨a, ha⟩ := Injective.factors (r.i ≫ R.map l) (U.map u)
    obtain ⟨b, hb⟩ := Injective.factors (r.r ≫ U.map u) (R.map l)
    have heq : U.map u ≫ a ≫ b = U.map u := by
      rw [←Category.assoc, ha, Category.assoc, hb, ←Category.assoc, r.retract, Category.id_comp]
    have hmin : u ≫ U.preimage (a ≫ b) = u := by
      apply U.map_injective
      rw [U.map_comp, U.map_preimage, heq]
    have hu' := he _ hmin
    have hiso : IsIso (a ≫ b) := by
      have := U.map_isIso (U.preimage (a ≫ b))
      rwa [U.map_preimage] at this
    let c := b ≫ inv (a ≫ b)
    have hac : a ≫ c = 𝟙 _ := by unfold c; rw [←Category.assoc, IsIso.hom_inv_id]
    have hfc : R.map l ≫ c = r.r ≫ U.map u := by
      have hu'' : U.map u ≫ inv (a ≫ b) = U.map u := by
        apply (cancel_mono (a ≫ b)).mp
        rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id, heq]
      unfold c
      rw [←Category.assoc, hb, Category.assoc, hu'']
    have hpr : Projective I := unlift_projective (Retract.projective
      (show Retract (U.obj I) (R.obj J) from ⟨a,c,hac⟩))
    obtain ⟨r'⟩ := third_retraction s t r.i r.r a c ha hfc hac
    exact ⟨I,u,hu,hi,hpr, ih (hI.of_surjective ((ModuleCat.epi_iff_surjective
      (cokernel.π u)).mp inferInstance)) r' hc'⟩

lemma small_dom (hc : ∀ i, ∀ a : A, (show A from e i) * a = a * (show A from e i))
    (z : ι)
    (henv : ∀ M : ModuleCat.{0} B, IsFiniteLength B M →
      ∃ (I : ModuleCat.{0} B) (f : M ⟶ I), Mono f ∧ Injective I ∧
        IsFiniteLength B I ∧ ∀ e : I ⟶ I, f ≫ e = f → IsIso e)
    (hf : IsFiniteLength B B) {d : ℕ} (hd : DominantDimensionAtLeast d (ModuleCat.of A A)) :
    DominantDimensionAtLeast d (ModuleCat.of B B) := by
  classical
  let R := (ModuleCat.restrictScalars f).obj (ModuleCat.of A A)
  let i : ULift.{u} B →ₗ[B] R :=
    (LinearMap.toSpanSingleton B R (e z)).comp ULift.moduleEquiv.toLinearMap
  let p : R →ₗ[B] ULift.{u} B := ULift.moduleEquiv.symm.toLinearMap.comp (e.coord z)
  have he : (e.coord z) (e z) = 1 := by
    rw [Module.Basis.coord_apply, Module.Basis.repr_self_apply, if_pos rfl]
  refine restrict_dom f e hc henv (M := ModuleCat.of B B) hf ?_ hd
  refine ⟨ModuleCat.ofHom (Y := R) i, ModuleCat.ofHom (X := R) p, ?_⟩
  ext x
  change ULift.up (e.coord z (x.down • e z)) = x
  rw [map_smul, he, smul_eq_mul, mul_one]
  rfl

lemma small_pd (hc : ∀ i, ∀ a : A, (show A from e i) * a = a * (show A from e i))
    (z : ι) (hz : e z = (1 : A)) {d : ℕ}
    (hp : ∀ X : ModuleCat.{u} A, HasProjectiveDimensionLE X d)
    (M : ModuleCat.{0} B) : HasProjectiveDimensionLE M d := by
  classical
  have h1 : (e.coord z) (1 : A) = 1 := by
    rw [← hz, Module.Basis.coord_apply, Module.Basis.repr_self_apply, if_pos rfl]
  let X := (ModuleCat.uliftFunctor.{u,0} B).obj M
  obtain ⟨r⟩ := retraction_coinduce f (e.coord z) h1 (basis_right f e hc z) X
  have ht := pd_restrict f (ModuleCat.projective_of_free e)
    ((ModuleCat.coextendScalars.{0,u,u} f).obj X) d (hp _)
  exact unlift_pd M d (r.hasProjectiveDimensionLT (d+1))

-- A nonzero module has a small simple submodule, obtained inside one cyclic module.
universe v
lemma cyclic_atom {R : Type v} [Ring R] (hr : IsFiniteLength R R)
    (X : Type*) [AddCommGroup X] [Module R X] [Nontrivial X] :
    ∃ (S : ModuleCat.{v} R) (g : S →ₗ[R] X), Simple S ∧ Function.Injective g := by
  obtain ⟨x,hx⟩ := exists_ne (0 : X)
  let p := LinearMap.toSpanSingleton R X x
  let Q := R ⧸ p.ker
  let i := p.range.subtype.comp p.quotKerEquivRange.toLinearMap
  have hne : Nontrivial Q := by
    have hn : p.range ≠ ⊥ := by
      rw [Ne, LinearMap.range_eq_bot]
      intro hp
      apply hx
      have := DFunLike.congr_fun hp (1 : R)
      simpa [p] using this
    have := Submodule.nontrivial_iff_ne_bot.mpr hn
    exact p.quotKerEquivRange.symm.injective.nontrivial
  have hfin := (isFiniteLength_iff_isNoetherian_isArtinian.mp
    (hr.of_surjective p.ker.mkQ_surjective)).2
  obtain ⟨L,hL⟩ := IsAtomic.exists_atom (Submodule R Q)
  refine ⟨ModuleCat.of R L, i.comp L.subtype, simple_iff_isSimpleModule.mpr
    (isSimpleModule_iff_isAtom.mpr hL), ?_⟩
  exact (p.range.subtype_injective.comp p.quotKerEquivRange.injective).comp L.subtype_injective

-- Remove duplicates in a finite covering list of simples.
lemma count_cover {n : ℕ} (T : Fin n → ModuleCat.{0} B)
    (ht : ∀ i, Simple (T i))
    (hc : ∀ M : ModuleCat.{0} B, Simple M → ∃ i, Nonempty (T i ≅ M)) :
    ∃ m ≤ n, HasSimpleCount B m := by
  classical
  let s : Setoid (Fin n) :=
    { r := fun i j => Nonempty (T i ≅ T j)
      iseqv := ⟨fun i => ⟨Iso.refl _⟩, fun ⟨e⟩ => ⟨e.symm⟩, fun ⟨e⟩ ⟨f⟩ => ⟨e.trans f⟩⟩ }
  let l := Fintype.equivFin (Quotient s)
  have hle := Fintype.card_le_of_surjective (Quotient.mk s) Quotient.mk_surjective
  rw [Fintype.card_fin] at hle
  refine ⟨_, hle, (fun i => T (l.symm i).out), fun i => ht _, ?_⟩
  intro M hm
  obtain ⟨i,⟨ei⟩⟩ := hc M hm
  refine ⟨l (Quotient.mk s i), ?_, ?_⟩
  · have ho : l.symm (l (Quotient.mk s i)) = Quotient.mk s i := l.symm_apply_apply _
    obtain ⟨g⟩ : Nonempty (T (l.symm (l (Quotient.mk s i))).out ≅ T i) :=
      Quotient.exact ((Quotient.out_eq _).trans ho)
    exact ⟨g.trans ei⟩
  · rintro j ⟨ej⟩
    have he : Quotient.mk s (l.symm j).out = Quotient.mk s i := Quotient.sound
      (show Nonempty (T (l.symm j).out ≅ T i) from ⟨ej.trans ei.symm⟩)
    rw [Quotient.out_eq] at he
    exact l.symm.injective (he.trans (l.symm_apply_apply _).symm)

-- Fix one small simple submodule inside each restricted A-simple.
-- Every small simple is among these up to isomorphism by coinduction
-- and evaluation at one of the central basis elements.
lemma count_restrict (hc : ∀ i, ∀ a : A, (show A from e i) * a = a * (show A from e i))
    (z : ι) {n : ℕ} (ha : IsFiniteLength A A) (hb : IsFiniteLength B B)
    (hn : HasSimpleCount A n) : ∃ m ≤ n, HasSimpleCount B m := by
  classical
  obtain ⟨S,hs,he⟩ := hn
  let R := ModuleCat.restrictScalars.{u} f
  let D := R.obj (ModuleCat.of A A)
  have hex : ∀ i, ∃ (T : ModuleCat.{0} B) (g : T →ₗ[B] (R.obj (S i))),
      Simple T ∧ Function.Injective g := by
    intro i
    have := (simple_iff_isSimpleModule' _).mp (hs i)
    have : Nontrivial (R.obj (S i)) := IsSimpleModule.nontrivial A (S i)
    exact cyclic_atom hb _
  choose T g ht hg using hex
  apply count_cover T ht
  intro M hm
  let Y := (ModuleCat.coextendScalars.{0,u,0} f).obj M
  have hm' := (simple_iff_isSimpleModule' _).mp hm
  have := IsSimpleModule.nontrivial B M
  obtain ⟨m, hm0⟩ := exists_ne (0 : M)
  have hny : Nontrivial Y := by
    let F := (LinearMap.toSpanSingleton B M m).comp (e.coord z)
    refine ⟨F, 0, fun h => hm0 ?_⟩
    change F = (0 : D →ₗ[B] M) at h
    have := DFunLike.congr_fun h (e z)
    simpa [F, Module.Basis.coord_apply, Module.Basis.repr_self_apply] using this
  obtain ⟨V,j,hv,hj⟩ := cyclic_atom ha Y
  obtain ⟨i,⟨l⟩,_⟩ := he V hv
  let w := (R.map (l.hom ≫ ModuleCat.ofHom j)).hom.comp (g i)
  have hw : Function.Injective w := (hj.comp
    ((ModuleCat.mono_iff_injective l.hom).mp inferInstance)).comp (hg i)
  let ev : ι → (R.obj Y) →ₗ[B] M := fun k =>
    { toFun := fun x => (show D →ₗ[B] M from x) (e k)
      map_add' := fun _ _ => rfl
      map_smul' := by
        intro b x
        change D →ₗ[B] M at x
        change x ((show A from e k) * f b) = b • x (e k)
        rw [hc]
        exact x.map_smul b (e k) }
  have ht' := (simple_iff_isSimpleModule' _).mp (ht i)
  have := IsSimpleModule.nontrivial B (T i)
  obtain ⟨x,hx⟩ := exists_ne (0 : T i)
  have hex : ∃ k, (ev k).comp w ≠ 0 := by
    by_contra! hh
    apply hx
    apply hw
    rw [map_zero]
    apply e.ext (f₁ := (show D →ₗ[B] M from w x)) (f₂ := (0 : D →ₗ[B] M))
    exact fun k => DFunLike.congr_fun (hh k) x
  obtain ⟨k,hk⟩ := hex
  exact ⟨i, ⟨(LinearEquiv.ofBijective _ (LinearMap.bijective_of_ne_zero hk)).toModuleIso⟩⟩

-- A failure of Baer’s criterion survives in any subalgebra containing
-- finitely many generators and their images with a linear projection.
lemma detect_noninj (ha : IsFiniteLength A A) (hi : ¬Injective (ModuleCat.of A A)) :
    ∃ s : Set A, s.Finite ∧ ∀ (C : Type) [Ring C] (l : C →+* A),
      s ⊆ Set.range l → ∀ p : ((ModuleCat.restrictScalars l).obj (ModuleCat.of A A)) →ₗ[C] C,
        (∀ c : C, p (l c) = c) → ¬Injective (ModuleCat.of C C) := by
  have h : ¬Module.Baer A A := fun h => hi
    ((Module.injective_iff_injective_object A A).mp h.injective)
  unfold Module.Baer at h
  push Not at h
  obtain ⟨J,g,hg⟩ := h
  have := (isFiniteLength_iff_isNoetherian_isArtinian.mp ha).1
  obtain ⟨n, x, hx⟩ := Module.Finite.exists_fin (R := A) (M := J)
  refine ⟨Set.range (fun i => (x i).val) ∪ Set.range (fun i => g (x i)),
    (Set.finite_range _).union (Set.finite_range _), ?_⟩
  intro C _ l hl p hp hc
  let I := J.comap l
  let w : I →ₗ[C] ((ModuleCat.restrictScalars l).obj (ModuleCat.of A J)) :=
    { toFun := fun y => (⟨l y.val,y.property⟩ : J)
      map_add' := by intro a b; apply Subtype.ext; exact map_add l a.val b.val
      map_smul' := by intro a b; apply Subtype.ext; exact map_mul l a b.val }
  let k := p.comp (((ModuleCat.restrictScalars l).map (ModuleCat.ofHom g)).hom.comp w)
  obtain ⟨u,hu⟩ := Module.Baer.of_injective
    ((Module.injective_iff_injective_object C C).mpr hc) I k
  let t := LinearMap.toSpanSingleton A A (l (u 1))
  have he : t.comp J.subtype = g := by
    apply LinearMap.ext_on hx
    rintro _ ⟨i,rfl⟩
    obtain ⟨c,hc'⟩ := hl (Or.inl (Set.mem_range_self i))
    obtain ⟨b,hb⟩ := hl (Or.inr (Set.mem_range_self i))
    have hI : c ∈ I := show l c ∈ J by rw [hc']; exact (x i).property
    have hq := hu c hI
    have hw : w ⟨c,hI⟩ = x i := Subtype.ext hc'
    change u c = p (g (w ⟨c,hI⟩)) at hq
    rw [hw, ← hb, hp] at hq
    change (x i).val * l (u 1) = g (x i)
    rw [← hc', ← map_mul, ← smul_eq_mul, ← u.map_smul,
      smul_eq_mul, mul_one, hq, hb]
  obtain ⟨a,ha,hn⟩ := hg t
  exact hn (DFunLike.congr_fun he ⟨a,ha⟩)

lemma center_down (hc : ∀ i, ∀ a : A, (show A from e i) * a = a * (show A from e i))
    (hf : Function.Injective f) (ha : IsConnectedRing A) : IsConnectedRing B := by
  intro b hb h
  have h' : ∀ a : A, f b * a = a * f b := by
    intro a
    have hmem : (show ((ModuleCat.restrictScalars f).obj (ModuleCat.of A A)) from a) ∈ Submodule.span B (Set.range e) := by rw [e.span_eq]; exact Submodule.mem_top
    refine Submodule.span_induction (s := Set.range e) (R := B) (p := fun x _ =>
      f b * (show A from x) = (show A from x) * f b) ?_ ?_ ?_ ?_ hmem
    · rintro _ ⟨i,rfl⟩
      exact (hc i _).symm
    · change f b * (0:A) = (0:A) * f b
      simp
    · intro x y _ _ hx hy
      change A at x y
      change f b * (x+y) = (x+y) * f b
      rw [mul_add, add_mul, hx, hy]
    · intro c x _ hx
      change A at x
      change f b * (f c * x) = f c * x * f b
      rw [← mul_assoc, ← map_mul, h c, map_mul, mul_assoc, hx, mul_assoc]
  rcases ha (f b) (by rw [← map_mul, hb]) h' with h0|h1
  · exact Or.inl (hf (h0.trans (map_zero f).symm))
  · exact Or.inr (hf (h1.trans (map_one f).symm))

section
variable {K : Type u} [Field K] [Algebra K A]
-- The field generated by finitely many constants is countable.
lemma small_field (s : Set K) (hs : s.Finite) :
    ∃ (k : Type) (_ : Field k) (_ : Algebra k K), s ⊆ Set.range (algebraMap k K) := by
  let L := Subfield.closure s
  have h : Countable L := Cardinal.mk_le_aleph0_iff.mp
    ((Subfield.cardinalMk_closure_le_max s).trans (max_le
      (by have := hs.countable.to_subtype; exact Cardinal.mk_le_aleph0) le_rfl))
  let k := Shrink.{0} L
  let : Field k := (equivShrink.{0} L).symm.field
  let v : k ≃+* L := (equivShrink.{0} L).symm.ringEquiv
  let j := L.subtype.comp v.toRingHom
  let : Algebra k K := j.toAlgebra
  refine ⟨k, inferInstance, inferInstance, fun x hx => ?_⟩
  let y : L := ⟨x, Subfield.subset_closure hx⟩
  exact ⟨v.symm y, congrArg Subtype.val (v.apply_symm_apply y)⟩

lemma small_span {m : ℕ} (b : Module.Basis (Fin m) K A)
    (s : Set A) (hs : s.Finite) :
    ∃ (k : Type) (_ : Field k) (_ : Algebra k K) (_ : Algebra k A) (_ : IsScalarTower k K A),
      s ⊆ Submodule.span k (Set.range b) := by
  let T := Set.range (fun p : s × Fin m => b.coord p.2 p.1.val)
  have : Finite s := hs
  obtain ⟨k,hk,ha,he⟩ := small_field T (Set.finite_range _)
  let : Algebra k A := Algebra.compHom A (algebraMap k K)
  have : IsScalarTower k K A := IsScalarTower.of_algebraMap_eq fun _ => rfl
  refine ⟨k,hk,ha,inferInstance,this,fun x hx => ?_⟩
  rw [SetLike.mem_coe]
  rw [← b.sum_repr x]
  apply Submodule.sum_mem
  intro i _
  obtain ⟨c,hc⟩ := he (Set.mem_range_self (⟨x,hx⟩,i))
  change algebraMap k K c = b.repr x i at hc
  rw [← hc, algebraMap_smul]
  exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self _))

variable {k : Type} [Field k] [Algebra k A]
lemma small_mult {m : ℕ} (b : Module.Basis (Fin m) K A)
    (hm : ∀ i j, b i * b j ∈ Submodule.span k (Set.range b)) (x y : A)
    (hx : x ∈ Submodule.span k (Set.range b)) (hy : y ∈ Submodule.span k (Set.range b)) :
    x * y ∈ Submodule.span k (Set.range b) := by
  let P := Submodule.span k (Set.range b)
  induction hx using Submodule.span_induction with
  | mem a h =>
    obtain ⟨i,rfl⟩ := h
    induction hy using Submodule.span_induction with
    | mem a h => obtain ⟨j,rfl⟩ := h; exact hm i j
    | zero => rw [mul_zero]; exact P.zero_mem
    | add a b _ _ ha hb => rw [mul_add]; exact P.add_mem ha hb
    | smul c a _ ha => rw [mul_smul_comm]; exact P.smul_mem c ha
  | zero => rw [zero_mul]; exact P.zero_mem
  | add a b _ _ ha hb => rw [add_mul]; exact P.add_mem ha hb
  | smul c a _ ha => rw [smul_mul_assoc]; exact P.smul_mem c ha

lemma field_basis (k : Type) [Field k] (K : Type u) [Field K] [Algebra k K] :
    ∃ (ι : Type u) (w : Module.Basis ι k K) (z : ι), w z = 1 := by
  have h : LinearIndepOn k id ({1} : Set K) := by
    rw [LinearIndepOn, linearIndependent_subsingleton_index_iff]
    exact fun x => (Set.mem_singleton_iff.mp x.property).symm ▸ one_ne_zero
  let w := Module.Basis.extend h
  let z := h.subset_extend (Set.subset_univ _) (Set.mem_singleton (1 : K))
  refine ⟨_, w, ⟨1,z⟩, ?_⟩
  simp [w]

lemma algebra_copy (L : Subalgebra k A) [Module.Finite k L] :
    ∃ (B : Type) (_ : Ring B) (_ : Algebra k B) (_ : Module.Finite k B) (f : B →+* A),
      Function.Injective f ∧ Set.range f = L := by
  have := Module.Finite.small.{0} k L
  let e := Shrink.algEquiv.{0} k L
  let f := L.val.toRingHom.comp e.toRingEquiv.toRingHom
  refine ⟨Shrink.{0} L, inferInstance, inferInstance, Module.Finite.equiv e.symm.toLinearEquiv,
    f, Subtype.val_injective.comp e.injective, ?_⟩
  ext x
  exact ⟨by rintro ⟨y,rfl⟩; exact (e y).property, fun h => ⟨e.symm ⟨x,h⟩, congrArg Subtype.val (e.apply_symm_apply ⟨x,h⟩)⟩⟩

-- Include the coordinates of 1, the multiplication table and the prescribed elements.
lemma small_algebra (K : Type u) [Field K] [Algebra K A] [Module.Finite K A] (s : Set A) (hs : s.Finite) :
    ∃ (k : Type) (_ : Field k) (_ : Algebra k K) (_ : Algebra k A) (_ : IsScalarTower k K A)
      (B : Type) (_ : Ring B) (_ : Algebra k B) (_ : Module.Finite k B) (f : B →+* A),
      Function.Injective f ∧ s ⊆ Set.range f ∧
      ∃ (m : ℕ) (b : Module.Basis (Fin m) K A), Set.range f = Submodule.span k (Set.range b) := by
  let b := Module.finBasis K A
  let t := Set.range (fun q : Fin (Module.finrank K A) × Fin (Module.finrank K A) => b q.1 * b q.2)
  obtain ⟨l,hl,hK,hA,hT,he⟩ := small_span b (insert 1 (s ∪ t))
    ((hs.union (Set.finite_range _)).insert 1)
  let P := Submodule.span l (Set.range b)
  have h1 : (1 : A) ∈ P := he (Set.mem_insert _ _)
  have hmul : ∀ i j, b i * b j ∈ P := fun i j =>
    he (Set.mem_insert_of_mem _ (Or.inr (Set.mem_range_self (i,j))))
  let L : Subalgebra l A :=
    { carrier := P
      one_mem' := h1
      zero_mem' := P.zero_mem
      add_mem' := fun hx hy => P.add_mem hx hy
      mul_mem' := fun hx hy => small_mult b hmul _ _ hx hy
      algebraMap_mem' := fun c => by
        have h := P.smul_mem c h1
        rw [Algebra.smul_def, mul_one] at h
        exact h }
  have hfin : Module.Finite l L := Module.Finite.iff_fg.mpr (Submodule.fg_span (Set.finite_range b))
  obtain ⟨B,hb,hab,hf,f,hfi,hR⟩ := algebra_copy L
  exact ⟨l,hl,hK,hA,hT,B,hb,hab,hf,f,hfi, fun x hx =>
    hR.symm ▸ (show x ∈ L from he (Set.mem_insert_of_mem _ (Or.inl hx))), _, b, hR⟩

variable [Algebra k K] [IsScalarTower k K A]
     {m : ℕ} (b : Module.Basis (Fin m) K A) (w : Module.Basis ι k K)

lemma coords_over_base (a : A) (ha : a ∈ Submodule.span k (Set.range b)) (j : Fin m) :
    ∃ y : k, algebraMap k K y = b.coord j a := by
  classical
  induction ha using Submodule.span_induction with
  | mem x h =>
    obtain ⟨i,rfl⟩ := h
    rw [Module.Basis.coord_apply, Module.Basis.repr_self_apply]
    split
    · exact ⟨1,map_one _⟩
    · exact ⟨0,map_zero _⟩
  | zero => exact ⟨0, by rw [map_zero, map_zero]⟩
  | add a b _ _ ha hb =>
    obtain ⟨x,hx⟩ := ha
    obtain ⟨y,hy⟩ := hb
    exact ⟨x+y, by rw [map_add, map_add, hx, hy]⟩
  | smul c a _ ha =>
    obtain ⟨x,hx⟩ := ha
    refine ⟨c*x,?_⟩
    rw [map_mul, hx, ← algebraMap_smul K c a, map_smul, smul_eq_mul]

-- Separate each coordinate of the original vector space basis, then use
-- independence of the field basis over the smaller field.
lemma central_indep (hf : Function.Injective f)
    (hR : Set.range f = Submodule.span k (Set.range b)) :
    LinearIndependent B (fun i => (show ((ModuleCat.restrictScalars f).obj (ModuleCat.of A A))
      from algebraMap K A (w i))) := by
  classical
  rw [linearIndependent_iff']
  intro s g hg i hi
  apply hf
  rw [map_zero]
  apply b.ext_elem
  intro j
  choose t ht using fun l => coords_over_base b (f (g l))
    (show f (g l) ∈ Submodule.span k (Set.range b) from
      (SetLike.mem_coe.mpr (by rw [← SetLike.mem_coe, ← hR]; exact Set.mem_range_self _))) j
  have hsum : ∑ l ∈ s, t l • w l = 0 := by
    change ∑ l ∈ s, f (g l) * algebraMap K A (w l) = 0 at hg
    have h := congrArg (b.coord j) hg
    rw [map_sum, map_zero] at h
    refine Eq.trans (Finset.sum_congr rfl fun l _ => ?_) h
    rw [← Algebra.commutes, ← Algebra.smul_def, map_smul, ← ht, smul_eq_mul,
      mul_comm, Algebra.smul_def]
  have hti := linearIndependent_iff'.mp w.linearIndependent s t hsum i hi
  rw [map_zero, Finsupp.zero_apply, ← Module.Basis.coord_apply, ← ht, hti, map_zero]

lemma central_span (hR : Set.range f = Submodule.span k (Set.range b)) :
    ⊤ ≤ Submodule.span B (Set.range (fun i =>
      (show ((ModuleCat.restrictScalars f).obj (ModuleCat.of A A)) from algebraMap K A (w i)))) := by
  let D := (ModuleCat.restrictScalars f).obj (ModuleCat.of A A)
  let v : ι → D := fun i => algebraMap K A (w i)
  let P := Submodule.span B (Set.range v)
  have hmul : ∀ (a : K) (j : Fin m), (show D from a • b j) ∈ P := by
    intro a j
    have hx : a ∈ Submodule.span k (Set.range w) := by rw [w.span_eq]; exact Submodule.mem_top
    have hh : ∀ i, ∀ c : k, (show D from (c • w i) • b j) ∈ P := by
      intro i c
      have hm : c • b j ∈ Set.range f := by
        rw [hR]
        exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self _))
      obtain ⟨y,hy⟩ := hm
      have h1 := P.smul_mem y (Submodule.subset_span (Set.mem_range_self (f := v) i))
      change (show D from f y * algebraMap K A (w i)) ∈ P at h1
      rw [hy, ← Algebra.commutes, ← Algebra.smul_def, smul_comm, ← smul_assoc] at h1
      exact h1
    rw [← w.linearCombination_repr a, Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_smul]
    exact Submodule.sum_mem P (fun i _ => hh _ _)
  intro x _
  have h := b.sum_repr x
  exact h ▸ (show (show D from ∑ j, b.repr x j • b j) ∈ P from
    Submodule.sum_mem P (fun j _ => hmul _ _))

end

set_option maxHeartbeats 800000 in
lemma basis_for_descent (K : Type u) [Field K] [Algebra K A] [Module.Finite K A]
    (s : Set A) (hs : s.Finite) :
    ∃ (l C : Type) (_ : Field l) (_ : Ring C) (_ : Algebra l C) (_ : Module.Finite l C)
      (g : C →+* A) (α : Type u) (v : Module.Basis α C
        ((ModuleCat.restrictScalars g).obj (ModuleCat.of A A))) (i : α),
      v i = (1 : A) ∧ Function.Injective g ∧ s ⊆ Set.range g ∧
        ∀ j, ∀ a : A, (show A from v j) * a = a * (show A from v j) := by
  obtain ⟨l,hl,hK,hA,hT,C,hC,hlC,hf,g,hg,hs',m,b,hR⟩ := small_algebra K s hs
  obtain ⟨α,w,z,hz⟩ := field_basis l K
  let v := Module.Basis.mk (central_indep g b w hg hR) (central_span g b w hR)
  refine ⟨l,C,hl,hC,hlC,hf,g,α,v,z,?_,hg,hs',?_⟩
  · rw [show v z = algebraMap K A (w z) from Module.Basis.mk_apply _ _ _, hz, map_one]
  · intro j a
    rw [show v j = algebraMap K A (w j) from Module.Basis.mk_apply _ _ _]
    exact Algebra.commutes _ _

-- Combine the finite witness with the transfer of both dimension inequalities.
-- The index bound survives because the number of simples can only decrease.
lemma small_witness (henv : ∀ (l C : Type) [Field l] [Ring C] [Algebra l C] [Module.Finite l C],
    ∀ M : ModuleCat.{0} C, IsFiniteLength C M →
      ∃ (I : ModuleCat.{0} C) (f : M ⟶ I), Mono f ∧ Injective I ∧
        IsFiniteLength C I ∧ ∀ e : I ⟶ I, f ≫ e = f → IsIso e)
    (K : Type u) [Field K] [Algebra K A] [Module.Finite K A] {n d : ℕ}
    (ha : IsConnectedRing A) (hn : HasSimpleCount A n) (hd : IsHigherAuslanderOfDimension A d) :
    ∃ (l C : Type) (_ : Field l) (_ : Ring C) (_ : Algebra l C) (_ : Module.Finite l C) (m : ℕ),
      m ≤ n ∧ IsConnectedRing C ∧ HasSimpleCount C m ∧ IsHigherAuslanderOfDimension C d := by
  classical
  have hA := (isArtinianRing_iff_isFiniteLength A).mp (IsArtinianRing.of_finite K A)
  have hi : ¬Injective (ModuleCat.of A A) := fun h =>
    hd.2.2.2.2 (dom_of_injective_projective h inferInstance _)
  obtain ⟨s,hs,hw⟩ := detect_noninj hA hi
  obtain ⟨l,C,hl,hC,hal,hf,g,α,v,z,hz,hg,hg',hc⟩ := basis_for_descent K s hs
  have hn' := hw C g hg' (v.coord z) (by
    intro c
    have h := (v.coord z).map_smul c (v z)
    change v.coord z (g c * (show A from v z)) = c * v.coord z (v z) at h
    rw [Module.Basis.coord_apply v z (v z), Module.Basis.repr_self_apply, if_pos rfl,
      hz, mul_one, mul_one] at h
    exact h)
  have hB := (isArtinianRing_iff_isFiniteLength C).mp (IsArtinianRing.of_finite l C)
  obtain ⟨m,hm,hct⟩ := count_restrict g v hc z hA hB hn
  have hpd := small_pd g v hc z hz hd.2.1
  have hdom := small_dom g v hc z (henv l C) hB hd.2.2.2.1
  exact ⟨l,C,hl,hC,hal,hf,m,hm,center_down g v hc hg ha,hct,
    higher_from_prefix hd.1 hn' hpd hdom⟩

end

theorem main : H1 → H2 → type_of% @OMA.S_mo_254522.main := by
  intro h1 h2 n
  refine ⟨2 ^ (4*n + 1), ?_⟩
  intro K A _ _ _ _ hconn count d h
  obtain ⟨l,C,hl,hC,ha,hf,m,hm,hc,hcount,hd⟩ := small_witness h1 K hconn count h
  have hn := at_least_two ((isArtinianRing_iff_isFiniteLength C).mp
    (IsArtinianRing.of_finite l C)) hd hcount
  obtain ⟨S, hs, he⟩ := hcount
  have est := combine_estimates l S he hd
    (fun M t hg => minimal_step (h1 l C) M t hg (Retract.refl M))
    (h2 l C m d S hn hc hd hs he)
  rw [← Nat.pow_add, show m+((2*m+1)+m) = 4*m+1 by omega] at est
  exact est.trans (Nat.pow_le_pow_right (by decide) (by omega))

end OMA.R_mo_254522_R1
