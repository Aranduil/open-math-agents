import OMAStatements.S_mo_457538
open OMA.S_mo_457538
open CategoryTheory

theorem ext_succ_subsingleton.{w, v, u} {C : Type u} [Category.{v} C] [Abelian C]
    [HasExt.{w} C] {S : ShortComplex C} (hS : S.ShortExact) (hP : Projective S.X₂) (X : C)
    (i : ℕ) (h : Subsingleton (Abelian.Ext.{w} S.X₁ X i)) :
    Subsingleton (Abelian.Ext.{w} S.X₃ X (i + 1)) := by
  refine subsingleton_of_forall_eq 0 fun x => ?_
  obtain ⟨y, rfl⟩ := Abelian.Ext.contravariant_sequence_exact₃ hS X x
    (Abelian.Ext.eq_zero_of_projective _) (n₀ := i) (by omega)
  rw [Subsingleton.elim y 0, Abelian.Ext.comp_zero]

theorem ext_one_subsingleton.{w, v, u} {C : Type u} [Category.{v} C] [Abelian C]
    [HasExt.{w} C] {S : ShortComplex C} (hS : S.ShortExact) (hP : Projective S.X₂) (X : C)
    (h : ∀ φ : S.X₁ ⟶ X, ∃ ψ : S.X₂ ⟶ X, S.f ≫ ψ = φ) :
    Subsingleton (Abelian.Ext.{w} S.X₃ X 1) := by
  refine subsingleton_of_forall_eq 0 fun x => ?_
  obtain ⟨y, rfl⟩ := Abelian.Ext.contravariant_sequence_exact₃ hS X x
    (Abelian.Ext.eq_zero_of_projective _) (n₀ := 0) (by omega)
  obtain ⟨φ, rfl⟩ := Abelian.Ext.homEquiv₀.symm.surjective y
  obtain ⟨ψ, rfl⟩ := h φ
  have e : Abelian.Ext.homEquiv₀.symm (S.f ≫ ψ) =
      (Abelian.Ext.mk₀ S.f).comp (Abelian.Ext.mk₀ ψ) (zero_add 0) := by
    rw [Abelian.Ext.mk₀_comp_mk₀]; rfl
  rw [e]
  exact hS.extClass_comp_assoc _

theorem ext_zero_subsingleton_iff.{w, v, u} {C : Type u} [Category.{v} C] [Abelian C]
    [HasExt.{w} C] (M X : C) :
    Subsingleton (Abelian.Ext.{w} M X 0) ↔ ∀ φ : M ⟶ X, φ = 0 := by
  rw [Abelian.Ext.homEquiv₀.subsingleton_congr]
  exact ⟨fun h φ => Subsingleton.elim _ _, fun h => ⟨fun a b => by rw [h a, h b]⟩⟩

theorem proj_span_idem.{u} {A : Type u} [Ring A] (e : A) (he : e * e = e) :
    Module.Projective A (Submodule.span A {e}) := by
  refine Module.Projective.of_split (Submodule.span A {e}).subtype
    ((LinearMap.toSpanSingleton A A e).codRestrict _ fun x =>
      Submodule.smul_mem _ x (Submodule.mem_span_singleton_self e)) ?_
  ext ⟨x, hx⟩
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hx
  change (a * e) * e = a * e
  rw [mul_assoc, he]

/-- One step: `0 → A v → A e → M → 0` with every map `A v → A` a right multiplication. -/
theorem step_ext.{u} {A : Type u} [Ring A] (e v : A) (he : e * e = e) (hve : v * e = v)
    (M : Type u) [AddCommGroup M] [Module A M] (g : Submodule.span A {e} →ₗ[A] M)
    (hg : Function.Surjective g) (hgv : ∀ x, g x = 0 ↔ (x : A) ∈ Submodule.span A {v})
    (hR : ∀ φ : Submodule.span A {v} →ₗ[A] A, ∃ w : A,
      v * w = φ ⟨v, Submodule.mem_span_singleton_self v⟩) :
    Subsingleton (Abelian.Ext.{u} (ModuleCat.of A M) (ModuleCat.of A A) 1) ∧
    ∀ i, Subsingleton (Abelian.Ext.{u} (ModuleCat.of A (Submodule.span A {v}))
        (ModuleCat.of A A) i) →
      Subsingleton (Abelian.Ext.{u} (ModuleCat.of A M) (ModuleCat.of A A) (i + 1)) := by
  have hle : Submodule.span A {v} ≤ Submodule.span A {e} := by
    rw [Submodule.span_singleton_le_iff_mem, Submodule.mem_span_singleton]
    exact ⟨v, hve⟩
  let f := Submodule.inclusion hle
  have hex : Function.Exact f g := by
    intro x
    rw [hgv]
    constructor
    · intro hx
      exact ⟨⟨x, hx⟩, rfl⟩
    · rintro ⟨y, rfl⟩
      exact y.2
  have w : ModuleCat.ofHom f ≫ ModuleCat.ofHom g = 0 := by
    rw [← ModuleCat.ofHom_comp, hex.linearMap_comp_eq_zero]
    rfl
  have hS : (ShortComplex.mk _ _ w).ShortExact :=
    ModuleCat.shortComplex_shortExact _ hex (Submodule.inclusion_injective hle) hg
  have hP : Projective (ModuleCat.of A (Submodule.span A {e})) := by
    have := proj_span_idem e he
    exact (ModuleCat.of A (Submodule.span A {e})).projective_of_categoryTheory_projective
  refine ⟨ext_one_subsingleton hS hP _ fun φ => ?_, fun i hi =>
    ext_succ_subsingleton hS hP _ i hi⟩
  obtain ⟨c, hc⟩ := hR φ.hom
  refine ⟨ModuleCat.ofHom ((LinearMap.toSpanSingleton A A c) ∘ₗ
    (Submodule.span A {e}).subtype), ?_⟩
  ext ⟨x, hx⟩
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hx
  have h1 : φ.hom ⟨a • v, hx⟩ = a • φ.hom ⟨v, Submodule.mem_span_singleton_self v⟩ := by
    rw [← map_smul]; rfl
  change (a • v) * c = φ.hom ⟨a • v, hx⟩
  rw [h1, ← hc, smul_eq_mul, smul_eq_mul, mul_assoc]

theorem chain_ext.{u} {A : Type u} [Ring A] (e u : ℕ → A) (N : ℕ)
    (he : ∀ j, e j * e j = e j) (hue : ∀ j, u j * e j = u j) (heu : ∀ j, e (j + 1) * u j = u j)
    (huu : ∀ j, u (j + 1) * u j = 0)
    (hL : ∀ j ≤ N, ∀ x, x * e (j + 1) = x → x * u j = 0 → ∃ w, w * u (j + 1) = x)
    (hR : ∀ j ≤ N, ∀ z, e (j + 1) * z = z → u (j + 1) * z = 0 → ∃ w, u j * w = z)
    (S : Type u) [AddCommGroup S] [Module A S] (g : Submodule.span A {e 0} →ₗ[A] S)
    (hg : Function.Surjective g) (hgv : ∀ x, g x = 0 ↔ (x : A) ∈ Submodule.span A {u 0})
    (h0 : ∀ φ : S →ₗ[A] A, φ = 0) :
    ∀ i ≤ N, Subsingleton (Abelian.Ext.{u} (ModuleCat.of A S) (ModuleCat.of A A) i) := by
  have hφ : ∀ j ≤ N, ∀ φ : Submodule.span A {u j} →ₗ[A] A, ∃ w : A,
      u j * w = φ ⟨u j, Submodule.mem_span_singleton_self _⟩ := by
    intro j hj φ
    apply hR j hj
    · rw [← smul_eq_mul, ← map_smul]
      congr 1
      exact Subtype.ext (heu j)
    · rw [← smul_eq_mul, ← map_smul]
      rw [show u (j + 1) • (⟨u j, Submodule.mem_span_singleton_self _⟩ :
        Submodule.span A {u j}) = 0 from Subtype.ext (huu j), map_zero]
  have key : ∀ i j, i + j + 1 ≤ N → Subsingleton
      (Abelian.Ext.{u} (ModuleCat.of A (Submodule.span A {u j})) (ModuleCat.of A A) (i + 1)) := by
    have st : ∀ j, j + 1 ≤ N → _ := fun j hj =>
      step_ext (e (j + 1)) (u (j + 1)) (he _) (hue _) (Submodule.span A {u j})
        (((LinearMap.toSpanSingleton A A (u j)).codRestrict (Submodule.span A {u j}) fun x =>
          Submodule.smul_mem _ x (Submodule.mem_span_singleton_self (u j))) ∘ₗ
          (Submodule.span A {e (j + 1)}).subtype)
        (by
          rintro ⟨y, hy⟩
          obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hy
          refine ⟨⟨a • e (j + 1), Submodule.smul_mem _ a
            (Submodule.mem_span_singleton_self _)⟩, Subtype.ext ?_⟩
          change (a * e (j + 1)) * u j = a * u j
          rw [mul_assoc, heu])
        (by
          rintro ⟨y, hy⟩
          obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hy
          rw [Submodule.mem_span_singleton]
          constructor
          · intro h
            have h' : (a * e (j + 1)) * u j = 0 := congrArg Subtype.val h
            obtain ⟨w, hw⟩ := hL j (by omega) (a * e (j + 1)) (by rw [mul_assoc, he]) h'
            exact ⟨w, hw⟩
          · rintro ⟨w, hw⟩
            apply Subtype.ext
            change (a • e (j + 1)) * u j = 0
            have hw' : w * u (j + 1) = a • e (j + 1) := hw
            rw [← hw', mul_assoc, huu, mul_zero])
        (hφ (j + 1) hj)
    intro i
    induction i with
    | zero => intro j hj; exact (st j (by omega)).1
    | succ i ih => intro j hj; exact (st j (by omega)).2 (i + 1) (ih (j + 1) (by omega))
  have st0 := step_ext (e 0) (u 0) (he 0) (hue 0) S g hg hgv (hφ 0 (Nat.zero_le _))
  intro i hi
  match i with
  | 0 => exact (ext_zero_subsingleton_iff _ _).mpr fun φ => ModuleCat.hom_ext (h0 φ.hom)
  | 1 => exact st0.1
  | i + 2 => exact st0.2 (i + 1) (key i 0 (by omega))

theorem disproof_of_family.{u} (K : Type u) [Field K] (n : ℕ) (hn : 1 ≤ n)
    (h : ∀ N : ℕ, ∃ (A : Type u) (_ : Ring A) (_ : Algebra K A) (_ : FiniteDimensional K A)
      (S : ModuleCat.{u} A), ¬ Injective (ModuleCat.of A A) ∧ HasSimpleCount A n ∧ Simple S ∧
        ∀ i ≤ N, Subsingleton (Abelian.Ext.{u} S (ModuleCat.of A A) i)) :
    ¬ (type_of% @OMA.S_mo_457538.main.{u}) := by
  intro hmain
  obtain ⟨b, hb⟩ := hmain K n hn
  obtain ⟨A, _, _, _, S, hinj, hc, hS, hext⟩ := h b
  obtain ⟨i, hi, hnt⟩ := hb A hinj hc S hS
  exact not_nontrivial_iff_subsingleton.mpr (hext i hi) hnt

theorem isSimpleModule_of_surjective.{u} {A D : Type u} [Ring A] [DivisionRing D] [Module A D]
    (g : A →+* D) (hg : Function.Surjective g) (hs : ∀ (a : A) (x : D), a • x = g a * x) :
    IsSimpleModule A D := by
  rw [isSimpleModule_iff_toSpanSingleton_surjective]
  refine ⟨inferInstance, fun x hx y => ?_⟩
  obtain ⟨a, ha⟩ := hg (y * x⁻¹)
  refine ⟨a, ?_⟩
  rw [LinearMap.toSpanSingleton_apply, hs, ha, mul_assoc, inv_mul_cancel₀ hx, mul_one]

theorem hasSimpleCount_of_surjective.{u} {A : Type u} [Ring A] {n : ℕ} {L : Fin n → Type u}
    [∀ i, DivisionRing (L i)] (f : A →+* (∀ i, L i)) (hf : Function.Surjective f)
    (hker : ∀ x, f x = 0 → IsNilpotent x) : HasSimpleCount A n := by
  let inst : ∀ i, Module A (L i) :=
    fun i => Module.compHom (L i) ((Pi.evalRingHom L i).comp f)
  have smul_def : ∀ i (a : A) (x : L i), a • x = f a i * x := fun i a x => rfl
  have hsimp : ∀ i, IsSimpleModule A (L i) := by
    intro i
    refine isSimpleModule_of_surjective ((Pi.evalRingHom L i).comp f) (fun y => ?_)
      fun a x => rfl
    obtain ⟨a, ha⟩ := hf (Pi.single i y)
    exact ⟨a, by rw [RingHom.comp_apply, ha, Pi.evalRingHom_apply, Pi.single_eq_same]⟩
  refine ⟨fun i => ModuleCat.of A (L i), fun i => ?_, fun i j hij => ?_, fun M hM => ?_⟩
  · have := hsimp i
    exact simple_of_isSimpleModule
  · rintro ⟨e⟩
    obtain ⟨a, ha⟩ := hf (Pi.single i 1)
    let φ : L i ≃ₗ[A] L j := e.toLinearEquiv
    have h1 : φ (a • (1 : L i)) = a • φ 1 := φ.map_smul a 1
    rw [smul_def, smul_def, ha, Pi.single_eq_same, Pi.single_eq_of_ne hij.symm, zero_mul,
      one_mul] at h1
    exact one_ne_zero (φ.injective (h1.trans φ.map_zero.symm))
  · have : IsSimpleModule A M := isSimpleModule_of_simple M
    have : Nontrivial M := IsSimpleModule.nontrivial A M
    have hann : ∀ x, f x = 0 → ∀ m : M, x • m = 0 := by
      intro x hx m
      by_contra hne
      obtain ⟨a, ha⟩ := IsSimpleModule.toSpanSingleton_surjective A hne m
      rw [LinearMap.toSpanSingleton_apply, ← mul_smul] at ha
      obtain ⟨k, hk⟩ := hker (a * x) (by rw [map_mul, hx, mul_zero])
      have hpow : ∀ k : ℕ, (a * x) ^ k • m = m := by
        intro k
        induction k with
        | zero => rw [pow_zero, one_smul]
        | succ k ih => rw [pow_succ, mul_smul, ha, ih]
      have h0 := hpow k
      rw [hk, zero_smul] at h0
      exact hne (by rw [← h0, smul_zero])
    obtain ⟨m, hm⟩ := exists_ne (0 : M)
    choose e he using fun i => hf (Pi.single i 1)
    have hsum : (∑ i, e i) • m = m := by
      have h := hann (∑ i, e i - 1) (by
        rw [map_sub, map_sum, map_one, sub_eq_zero, Finset.sum_congr rfl fun i _ => he i]
        exact Finset.univ_sum_single (1 : ∀ i, L i)) m
      rwa [sub_smul, one_smul, sub_eq_zero] at h
    have hex : ∃ i, e i • m ≠ 0 := by
      by_contra hcon
      push Not at hcon
      rw [Finset.sum_smul, Finset.sum_eq_zero fun i _ => hcon i] at hsum
      exact hm hsum.symm
    obtain ⟨i, hi⟩ := hex
    refine ⟨i, ?_⟩
    have := hsimp i
    let g : A →ₗ[A] L i := LinearMap.toSpanSingleton A (L i) 1
    have hg : ∀ a, g a = f a i := fun a => mul_one (f a i)
    have hgs : Function.Surjective g :=
      IsSimpleModule.toSpanSingleton_surjective A (one_ne_zero : (1 : L i) ≠ 0)
    let t : A →ₗ[A] M := LinearMap.toSpanSingleton A M (e i • m)
    have ht : ∀ a, t a = a • e i • m := fun a => rfl
    have hle : LinearMap.ker g ≤ LinearMap.ker t := by
      intro a ha
      rw [LinearMap.mem_ker, hg] at ha
      rw [LinearMap.mem_ker, ht, ← mul_smul]
      apply hann
      rw [map_mul, he]
      funext j
      rcases eq_or_ne j i with rfl | hj
      · rw [Pi.mul_apply, ha, zero_mul, Pi.zero_apply]
      · rw [Pi.mul_apply, Pi.single_eq_of_ne hj, mul_zero, Pi.zero_apply]
    let ψ : L i →ₗ[A] M :=
      ((LinearMap.ker g).liftQ t hle) ∘ₗ (g.quotKerEquivOfSurjective hgs).symm.toLinearMap
    have h2 : ψ (g 1) = t 1 := by
      have h3 : (g.quotKerEquivOfSurjective hgs).symm (g 1) = Submodule.Quotient.mk 1 := by
        rw [LinearEquiv.symm_apply_eq]
        rfl
      change (LinearMap.ker g).liftQ t hle ((g.quotKerEquivOfSurjective hgs).symm (g 1)) = t 1
      rw [h3]
      rfl
    have hψ : ψ ≠ 0 := by
      intro h
      rw [h, LinearMap.zero_apply, ht, one_smul] at h2
      exact hi h2.symm
    exact ⟨(LinearEquiv.ofBijective ψ (LinearMap.bijective_of_ne_zero hψ)).toModuleIso.symm⟩

theorem not_injective_of_no_extension.{u} {A : Type u} [Ring A] {X Y : Type u}
    [AddCommGroup X] [Module A X] [AddCommGroup Y] [Module A Y] (j : X →ₗ[A] Y)
    (hj : Function.Injective j) (φ : X →ₗ[A] A) (h : ¬ ∃ ψ : Y →ₗ[A] A, ψ ∘ₗ j = φ) :
    ¬ Injective (ModuleCat.of A A) := by
  intro hI
  have : Mono (ModuleCat.ofHom j) := (ModuleCat.mono_iff_injective _).mpr hj
  exact h ⟨(Injective.factorThru (ModuleCat.ofHom φ) (ModuleCat.ofHom j)).hom,
    congrArg ModuleCat.Hom.hom
      (Injective.comp_factorThru (ModuleCat.ofHom φ) (ModuleCat.ofHom j))⟩

section Mat
variable {K : Type*} [Field K] {r : ℕ}

/-- Entries of a matrix, extended by zero to all natural positions. -/
def ent (x : Matrix (Fin (2 * r + 1)) (Fin (2 * r + 1)) K) (a b : ℕ) : K :=
  if h : a < 2 * r + 1 ∧ b < 2 * r + 1 then x ⟨a, h.1⟩ ⟨b, h.2⟩ else 0

/-- Matrix with entries given by a function of natural positions. -/
def mkM (r : ℕ) (F : ℕ → ℕ → K) : Matrix (Fin (2 * r + 1)) (Fin (2 * r + 1)) K :=
  fun a b => F a b

theorem ent_fin (x : Matrix (Fin (2 * r + 1)) (Fin (2 * r + 1)) K) (a b : Fin (2 * r + 1)) :
    ent x a b = x a b := dif_pos ⟨a.2, b.2⟩

theorem ent_mkM (F : ℕ → ℕ → K) {a b : ℕ} (ha : a ≤ 2 * r) (hb : b ≤ 2 * r) :
    ent (mkM r F) a b = F a b := dif_pos ⟨by omega, by omega⟩

theorem ent_out (x : Matrix (Fin (2 * r + 1)) (Fin (2 * r + 1)) K) {a b : ℕ}
    (h : 2 * r < a ∨ 2 * r < b) : ent x a b = 0 := dif_neg (by omega)

theorem ent_ext {x y : Matrix (Fin (2 * r + 1)) (Fin (2 * r + 1)) K}
    (h : ∀ a b, a ≤ 2 * r → b ≤ 2 * r → ent x a b = ent y a b) : x = y := by
  ext a b
  have := h a b (by omega) (by omega)
  rwa [ent_fin, ent_fin] at this

theorem ent_add (x y : Matrix (Fin (2 * r + 1)) (Fin (2 * r + 1)) K) (a b : ℕ) :
    ent (x + y) a b = ent x a b + ent y a b := by
  unfold ent; split_ifs <;> simp

theorem ent_zero (a b : ℕ) : ent (0 : Matrix (Fin (2 * r + 1)) (Fin (2 * r + 1)) K) a b = 0 := by
  unfold ent; split_ifs <;> simp

theorem ent_mul (x y : Matrix (Fin (2 * r + 1)) (Fin (2 * r + 1)) K) {a b : ℕ}
    (ha : a ≤ 2 * r) (hb : b ≤ 2 * r) :
    ent (x * y) a b = ∑ l ∈ Finset.range (2 * r + 1), ent x a l * ent y l b := by
  rw [Finset.sum_range]
  unfold ent
  rw [dif_pos ⟨by omega, by omega⟩, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [dif_pos ⟨by omega, l.2⟩, dif_pos ⟨l.2, by omega⟩]

/-- Diagonal matrix. -/
def dg (r : ℕ) (d : ℕ → K) : Matrix (Fin (2 * r + 1)) (Fin (2 * r + 1)) K :=
  mkM r fun a b => if a = b then d b else 0

/-- Matrix supported just below the diagonal. -/
def sd (r : ℕ) (c : ℕ → K) : Matrix (Fin (2 * r + 1)) (Fin (2 * r + 1)) K :=
  mkM r fun a b => if a = b + 1 then c b else 0

theorem ent_mul_dg (x : Matrix (Fin (2 * r + 1)) (Fin (2 * r + 1)) K) (d : ℕ → K) {a b : ℕ}
    (ha : a ≤ 2 * r) (hb : b ≤ 2 * r) : ent (x * dg r d) a b = ent x a b * d b := by
  rw [ent_mul _ _ ha hb, Finset.sum_eq_single b]
  · rw [dg, ent_mkM _ hb hb, if_pos rfl]
  · intro l hl hne
    rw [dg, ent_mkM _ (by have := Finset.mem_range.mp hl; omega) hb, if_neg hne, mul_zero]
  · intro h
    exact absurd (Finset.mem_range.mpr (by omega)) h

theorem ent_dg_mul (x : Matrix (Fin (2 * r + 1)) (Fin (2 * r + 1)) K) (d : ℕ → K) {a b : ℕ}
    (ha : a ≤ 2 * r) (hb : b ≤ 2 * r) : ent (dg r d * x) a b = d a * ent x a b := by
  rw [ent_mul _ _ ha hb, Finset.sum_eq_single a]
  · rw [dg, ent_mkM _ ha ha, if_pos rfl]
  · intro l hl hne
    rw [dg, ent_mkM _ ha (by have := Finset.mem_range.mp hl; omega), if_neg (Ne.symm hne),
      zero_mul]
  · intro h
    exact absurd (Finset.mem_range.mpr (by omega)) h

theorem ent_mul_sd (x : Matrix (Fin (2 * r + 1)) (Fin (2 * r + 1)) K) (c : ℕ → K) {a b : ℕ}
    (ha : a ≤ 2 * r) (hb : b ≤ 2 * r) : ent (x * sd r c) a b = ent x a (b + 1) * c b := by
  rw [ent_mul _ _ ha hb]
  by_cases h : b + 1 ≤ 2 * r
  · rw [Finset.sum_eq_single (b + 1)]
    · rw [sd, ent_mkM _ h hb, if_pos rfl]
    · intro l hl hne
      rw [sd, ent_mkM _ (by have := Finset.mem_range.mp hl; omega) hb, if_neg hne, mul_zero]
    · intro h'
      exact absurd (Finset.mem_range.mpr (by omega)) h'
  · rw [ent_out x (Or.inr (by omega)), zero_mul]
    refine Finset.sum_eq_zero fun l hl => ?_
    have := Finset.mem_range.mp hl
    rw [sd, ent_mkM _ (by omega) hb, if_neg (by omega), mul_zero]

theorem ent_sd_mul (x : Matrix (Fin (2 * r + 1)) (Fin (2 * r + 1)) K) (c : ℕ → K) {a b : ℕ}
    (ha : a + 1 ≤ 2 * r) (hb : b ≤ 2 * r) :
    ent (sd r c * x) (a + 1) b = c a * ent x a b := by
  rw [ent_mul _ _ ha hb, Finset.sum_eq_single a]
  · rw [sd, ent_mkM _ ha (by omega), if_pos rfl]
  · intro l hl hne
    rw [sd, ent_mkM _ ha (by have := Finset.mem_range.mp hl; omega), if_neg (by omega), zero_mul]
  · intro h
    exact absurd (Finset.mem_range.mpr (by omega)) h

theorem ent_sd_mul_zero (x : Matrix (Fin (2 * r + 1)) (Fin (2 * r + 1)) K) (c : ℕ → K) {b : ℕ}
    (hb : b ≤ 2 * r) : ent (sd r c * x) 0 b = 0 := by
  rw [ent_mul _ _ (Nat.zero_le _) hb]
  refine Finset.sum_eq_zero fun l hl => ?_
  have := Finset.mem_range.mp hl
  rw [sd, ent_mkM _ (Nat.zero_le _) (by omega), if_neg (by omega), zero_mul]

/-- The algebra: lower triangular, constant diagonal on odd positions and on positive even
positions, and entries `γ + δ t b` at `(b+1, b)` for odd `b`. -/
structure Adm (t : ℕ → K) (x : Matrix (Fin (2 * r + 1)) (Fin (2 * r + 1)) K) : Prop where
  tri : ∀ a b, a < b → ent x a b = 0
  dm : ∃ α, ∀ a, a % 2 = 1 → a ≤ 2 * r → ent x a a = α
  dn : ∃ β, ∀ a, a % 2 = 0 → a ≠ 0 → a ≤ 2 * r → ent x a a = β
  nm : ∃ γ δ, ∀ b, b % 2 = 1 → b ≤ 2 * r → ent x (b + 1) b = γ + δ * t b

theorem Adm.mul_diag {t : ℕ → K} {x y : Matrix (Fin (2 * r + 1)) (Fin (2 * r + 1)) K}
    (hx : Adm t x) (hy : Adm t y) {a : ℕ} (ha : a ≤ 2 * r) :
    ent (x * y) a a = ent x a a * ent y a a := by
  rw [ent_mul _ _ ha ha, Finset.sum_eq_single a]
  · intro l _ hne
    rcases lt_or_gt_of_ne hne with h | h
    · rw [hy.tri l a h, mul_zero]
    · rw [hx.tri a l h, zero_mul]
  · intro h
    exact absurd (Finset.mem_range.mpr (by omega)) h

theorem Adm.mul {t : ℕ → K} {x y : Matrix (Fin (2 * r + 1)) (Fin (2 * r + 1)) K}
    (hx : Adm t x) (hy : Adm t y) : Adm t (x * y) := by
  obtain ⟨α, hα⟩ := hx.dm
  obtain ⟨α', hα'⟩ := hy.dm
  obtain ⟨β, hβ⟩ := hx.dn
  obtain ⟨β', hβ'⟩ := hy.dn
  obtain ⟨γ, δ, hγ⟩ := hx.nm
  obtain ⟨γ', δ', hγ'⟩ := hy.nm
  refine ⟨fun a b hab => ?_, ⟨α * α', fun a h1 h2 => ?_⟩, ⟨β * β', fun a h1 h2 h3 => ?_⟩,
    ⟨β * γ' + γ * α', β * δ' + δ * α', fun b h1 h2 => ?_⟩⟩
  · by_cases hb : b ≤ 2 * r
    · rw [ent_mul _ _ (by omega) hb]
      refine Finset.sum_eq_zero fun l _ => ?_
      rcases lt_or_ge a l with h | h
      · rw [hx.tri a l h, zero_mul]
      · rw [hy.tri l b (by omega), mul_zero]
    · exact ent_out _ (Or.inr (by omega))
  · rw [hx.mul_diag hy h2, hα a h1 h2, hα' a h1 h2]
  · rw [hx.mul_diag hy h3, hβ a h1 h2 h3, hβ' a h1 h2 h3]
  · have hb : b + 1 ≤ 2 * r := by omega
    rw [ent_mul _ _ hb h2, Finset.sum_eq_add_of_mem (b + 1) b
      (Finset.mem_range.mpr (by omega)) (Finset.mem_range.mpr (by omega)) (by omega)]
    · rw [hβ (b + 1) (by omega) (by omega) hb, hγ' b h1 h2, hγ b h1 h2, hα' b h1 h2]
      ring
    · intro l _ hl
      rcases lt_or_ge l b with h | h
      · rw [hy.tri l b h, mul_zero]
      · rw [hx.tri (b + 1) l (by omega), zero_mul]

theorem Adm.add {t : ℕ → K} {x y : Matrix (Fin (2 * r + 1)) (Fin (2 * r + 1)) K}
    (hx : Adm t x) (hy : Adm t y) : Adm t (x + y) := by
  obtain ⟨α, hα⟩ := hx.dm
  obtain ⟨α', hα'⟩ := hy.dm
  obtain ⟨β, hβ⟩ := hx.dn
  obtain ⟨β', hβ'⟩ := hy.dn
  obtain ⟨γ, δ, hγ⟩ := hx.nm
  obtain ⟨γ', δ', hγ'⟩ := hy.nm
  refine ⟨fun a b hab => ?_, ⟨α + α', fun a h1 h2 => ?_⟩, ⟨β + β', fun a h1 h2 h3 => ?_⟩,
    ⟨γ + γ', δ + δ', fun b h1 h2 => ?_⟩⟩
  · rw [ent_add, hx.tri a b hab, hy.tri a b hab, add_zero]
  · rw [ent_add, hα a h1 h2, hα' a h1 h2]
  · rw [ent_add, hβ a h1 h2 h3, hβ' a h1 h2 h3]
  · rw [ent_add, hγ b h1 h2, hγ' b h1 h2]
    ring

theorem Adm.scalar (t : ℕ → K) (k : K) :
    Adm (r := r) t (algebraMap K (Matrix (Fin (2 * r + 1)) (Fin (2 * r + 1)) K) k) := by
  have h : algebraMap K (Matrix (Fin (2 * r + 1)) (Fin (2 * r + 1)) K) k =
      mkM r fun a b => if a = b then k else 0 := by
    ext a b
    rw [Matrix.algebraMap_matrix_apply, mkM]
    simp [Fin.ext_iff]
  rw [h]
  refine ⟨fun a b hab => ?_, ⟨k, fun a h1 h2 => ?_⟩, ⟨k, fun a h1 h2 h3 => ?_⟩,
    ⟨0, 0, fun b h1 h2 => ?_⟩⟩
  · by_cases hb : b ≤ 2 * r
    · rw [ent_mkM _ (by omega) hb, if_neg (by omega)]
    · exact ent_out _ (Or.inr (by omega))
  · rw [ent_mkM _ h2 h2, if_pos rfl]
  · rw [ent_mkM _ h3 h3, if_pos rfl]
  · rw [ent_mkM _ (by omega) h2, if_neg (by omega), zero_mul, add_zero]

/-- The algebra as a subalgebra of the matrix algebra. -/
def alg (r : ℕ) (t : ℕ → K) : Subalgebra K (Matrix (Fin (2 * r + 1)) (Fin (2 * r + 1)) K) where
  carrier := {x | Adm t x}
  mul_mem' hx hy := Adm.mul hx hy
  add_mem' hx hy := Adm.add hx hy
  algebraMap_mem' k := Adm.scalar t k

/-- Diagonal of the idempotent of the `j`-th projective. -/
def dj (j b : ℕ) : K := if (b = 0 ↔ j = 0) ∧ b % 2 = j % 2 then 1 else 0

/-- Coefficients of the `j`-th map. -/
def cj (t : ℕ → K) (j b : ℕ) : K :=
  if j % 2 = 0 then (if b = j then 1 else 0) else (if b % 2 = 1 then t b - t j else 0)

theorem adm_dg' (t d : ℕ → K) (h1 : ∀ a, a % 2 = 1 → d a = d 1)
    (h2 : ∀ a, a % 2 = 0 → a ≠ 0 → d a = d 2) : Adm (r := r) t (dg r d) := by
  refine ⟨fun a b hab => ?_, ⟨d 1, fun a h3 h4 => ?_⟩,
    ⟨d 2, fun a h3 h4 h5 => ?_⟩, ⟨0, 0, fun b h3 h4 => ?_⟩⟩
  · by_cases hb : b ≤ 2 * r
    · rw [dg, ent_mkM _ (by omega) hb, if_neg (by omega)]
    · exact ent_out _ (Or.inr (by omega))
  · rw [dg, ent_mkM _ h4 h4, if_pos rfl, h1 a h3]
  · rw [dg, ent_mkM _ h5 h5, if_pos rfl, h2 a h3 h4]
  · rw [dg, ent_mkM _ (by omega) h4, if_neg (by omega), zero_mul, add_zero]

theorem adm_dg (t : ℕ → K) (j : ℕ) : Adm (r := r) t (dg r (dj j)) :=
  adm_dg' t _ (fun a h => if_congr (by omega) rfl rfl)
    (fun a h h' => if_congr (by omega) rfl rfl)

theorem adm_sd (t : ℕ → K) (j : ℕ) : Adm (r := r) t (sd r (cj t j)) := by
  refine ⟨fun a b hab => ?_, ⟨0, fun a h1 h2 => ?_⟩, ⟨0, fun a h1 h2 h3 => ?_⟩,
    ⟨if j % 2 = 0 then 0 else -t j, if j % 2 = 0 then 0 else 1, fun b h1 h2 => ?_⟩⟩
  · by_cases hb : b ≤ 2 * r
    · rw [sd, ent_mkM _ (by omega) hb, if_neg (by omega)]
    · exact ent_out _ (Or.inr (by omega))
  · rw [sd, ent_mkM _ h2 h2, if_neg (by omega)]
  · rw [sd, ent_mkM _ h3 h3, if_neg (by omega)]
  · rw [sd, ent_mkM _ (by omega) h2, if_pos rfl, cj]
    split_ifs with h3 h4
    · omega
    · ring
    · ring

theorem exL {t : ℕ → K} (ht : Function.Injective t) {j : ℕ} (hj : j + 3 ≤ 2 * r)
    {x : Matrix (Fin (2 * r + 1)) (Fin (2 * r + 1)) K} (hx : Adm t x)
    (h1 : ∀ a b, a ≤ 2 * r → b ≤ 2 * r → ¬ (b ≠ 0 ∧ b % 2 = (j + 1) % 2) → ent x a b = 0)
    (h2 : ∀ a b, a ≤ 2 * r → b + 1 ≤ 2 * r → ent x a (b + 1) * cj t j b = 0) :
    ∃ w, Adm t w ∧ w * sd r (cj t (j + 1)) = x := by
  obtain ⟨α, hα⟩ := hx.dm
  obtain ⟨β, hβ⟩ := hx.dn
  obtain ⟨γ, δ, hγ⟩ := hx.nm
  rcases Nat.mod_two_eq_zero_or_one j with hp | hp
  · have hcol : ∀ a, a ≤ 2 * r → ent x a (j + 1) = 0 := by
      intro a ha
      have := h2 a j ha (by omega)
      rwa [cj, if_pos hp, if_pos rfl, mul_one] at this
    have hα0 : α = 0 := by rw [← hα (j + 1) (by omega) (by omega), hcol _ (by omega)]
    have hz : γ + δ * t (j + 1) = 0 := by
      rw [← hγ (j + 1) (by omega) (by omega), hcol _ (by omega)]
    have hne : ∀ b, b ≠ j + 1 → t b - t (j + 1) ≠ 0 := fun b hb =>
      sub_ne_zero.mpr fun h => hb (ht h)
    refine ⟨mkM r fun a b => if b % 2 = 0 ∧ b ≠ 0 then (if b = j + 2 then
      (if a = b then δ else 0) else ent x a (b - 1) / (t (b - 1) - t (j + 1))) else 0,
      ⟨fun a b hab => ?_, ⟨0, fun a h3 h4 => ?_⟩, ⟨δ, fun a h3 h4 h5 => ?_⟩,
        ⟨0, 0, fun b h3 h4 => ?_⟩⟩, ent_ext fun a b ha hb => ?_⟩
    · by_cases hb : b ≤ 2 * r
      · rw [ent_mkM _ (by omega) hb]
        split_ifs with h3 h4 h5
        · omega
        · rfl
        · rcases Nat.lt_or_ge a (b - 1) with h | h
          · rw [hx.tri _ _ h, zero_div]
          · obtain rfl : a = b - 1 := by omega
            rw [hα (b - 1) (by omega) (by omega), hα0, zero_div]
        · rfl
      · exact ent_out _ (Or.inr (by omega))
    · rw [ent_mkM _ h4 h4, if_neg (by omega)]
    · rw [ent_mkM _ h5 h5, if_pos ⟨h3, h4⟩]
      by_cases h6 : a = j + 2
      · rw [if_pos h6, if_pos rfl]
      · rw [if_neg h6]
        obtain ⟨c, rfl⟩ : ∃ c, a = c + 1 := ⟨a - 1, by omega⟩
        rw [Nat.add_sub_cancel, hγ c (by omega) (by omega), div_eq_iff (hne c (by omega))]
        linear_combination hz
    · rw [ent_mkM _ (by omega) h4, if_neg (by omega), zero_mul, add_zero]
    · rw [ent_mul_sd _ _ ha hb, cj, if_neg (by omega)]
      by_cases hb2 : b % 2 = 1
      · rw [if_pos hb2, ent_mkM _ ha (by omega), if_pos ⟨by omega, by omega⟩]
        by_cases hb3 : b = j + 1
        · subst hb3
          rw [sub_self, mul_zero, hcol a ha]
        · rw [if_neg (by omega), Nat.add_sub_cancel, div_mul_cancel₀ _ (hne b hb3)]
      · rw [if_neg hb2, mul_zero, h1 a b ha hb (by omega)]
  · have hcol : ∀ a b, a ≤ 2 * r → b ≤ 2 * r → b ≠ j + 1 → ent x a b = 0 := by
      intro a b ha hb hne
      by_cases hb2 : b ≠ 0 ∧ b % 2 = (j + 1) % 2
      · obtain ⟨c, rfl⟩ : ∃ c, b = c + 1 := ⟨b - 1, by omega⟩
        have := h2 a c ha hb
        rw [cj, if_neg (by omega), if_pos (by omega)] at this
        exact (mul_eq_zero.mp this).resolve_right (sub_ne_zero.mpr fun h => hne (by rw [ht h]))
      · exact h1 a b ha hb hb2
    have hβ0 : β = 0 := by
      rw [← hβ (j + 3) (by omega) (by omega) hj, hcol _ _ hj hj (by omega)]
    refine ⟨mkM r fun a b => if b = j + 2 then ent x a (j + 1) else if b % 2 = 1 then
      (if a = b then ent x (j + 2) (j + 1) else if a = b + 1 then ent x (j + 3) (j + 1) else 0)
        else 0,
      ⟨fun a b hab => ?_, ⟨ent x (j + 2) (j + 1), fun a h3 h4 => ?_⟩, ⟨0, fun a h3 h4 h5 => ?_⟩,
        ⟨ent x (j + 3) (j + 1), 0, fun b h3 h4 => ?_⟩⟩, ent_ext fun a b ha hb => ?_⟩
    · by_cases hb : b ≤ 2 * r
      · rw [ent_mkM _ (by omega) hb]
        split_ifs with h3 h4 h5 h6
        · rcases Nat.lt_or_ge a (j + 1) with h | h
          · exact hx.tri _ _ h
          · obtain rfl : a = j + 1 := by omega
            rw [hβ (j + 1) (by omega) (by omega) (by omega), hβ0]
        · omega
        · omega
        · rfl
        · rfl
      · exact ent_out _ (Or.inr (by omega))
    · rw [ent_mkM _ h4 h4]
      by_cases h5 : a = j + 2
      · rw [if_pos h5, h5]
      · rw [if_neg h5, if_pos h3, if_pos rfl]
    · rw [ent_mkM _ h5 h5, if_neg (by omega), if_neg (by omega)]
    · rw [ent_mkM _ (by omega) h4, zero_mul, add_zero]
      by_cases h5 : b = j + 2
      · rw [if_pos h5, h5]
      · rw [if_neg h5, if_pos h3, if_neg (by omega), if_pos rfl]
    · rw [ent_mul_sd _ _ ha hb, cj, if_pos (by omega)]
      by_cases hb2 : b = j + 1
      · rw [if_pos hb2, ent_mkM _ ha (by omega), if_pos (by omega), mul_one, hb2]
      · rw [if_neg hb2, mul_zero, hcol a b ha hb hb2]

theorem exL0 {t : ℕ → K} (hr : 1 ≤ r)
    {x : Matrix (Fin (2 * r + 1)) (Fin (2 * r + 1)) K}
    (h1 : ∀ a b, a ≤ 2 * r → b ≤ 2 * r → b ≠ 0 → ent x a b = 0) (h2 : ent x 0 0 = 0) :
    ∃ w, Adm t w ∧ w * sd r (cj t 0) = x := by
  refine ⟨mkM r fun a b => if b = 1 then ent x a 0 else if b % 2 = 1 then
    (if a = b then ent x 1 0 else if a = b + 1 then ent x 2 0 else 0) else 0,
    ⟨fun a b hab => ?_, ⟨ent x 1 0, fun a h3 h4 => ?_⟩, ⟨0, fun a h3 h4 h5 => ?_⟩,
      ⟨ent x 2 0, 0, fun b h3 h4 => ?_⟩⟩, ent_ext fun a b ha hb => ?_⟩
  · by_cases hb : b ≤ 2 * r
    · rw [ent_mkM _ (by omega) hb]
      split_ifs with h3 h4 h5 h6
      · obtain rfl : a = 0 := by omega
        exact h2
      · omega
      · omega
      · rfl
      · rfl
    · exact ent_out _ (Or.inr (by omega))
  · rw [ent_mkM _ h4 h4]
    by_cases h5 : a = 1
    · rw [if_pos h5, h5]
    · rw [if_neg h5, if_pos h3, if_pos rfl]
  · rw [ent_mkM _ h5 h5, if_neg (by omega), if_neg (by omega)]
  · rw [ent_mkM _ (by omega) h4, zero_mul, add_zero]
    by_cases h5 : b = 1
    · rw [if_pos h5, h5]
    · rw [if_neg h5, if_pos h3, if_neg (by omega), if_pos rfl]
  · rw [ent_mul_sd _ _ ha hb, cj, if_pos (by omega)]
    by_cases hb2 : b = 0
    · rw [if_pos hb2, ent_mkM _ ha (by omega), if_pos (by omega), mul_one, hb2]
    · rw [if_neg hb2, mul_zero, h1 a b ha hb hb2]

theorem exR {t : ℕ → K} (ht : Function.Injective t) {j : ℕ} (hj : j + 3 ≤ 2 * r)
    {z : Matrix (Fin (2 * r + 1)) (Fin (2 * r + 1)) K} (hz : Adm t z)
    (h1 : ∀ a b, a ≤ 2 * r → b ≤ 2 * r → ¬ (a ≠ 0 ∧ a % 2 = (j + 1) % 2) → ent z a b = 0)
    (h2 : ∀ a b, a + 1 ≤ 2 * r → b ≤ 2 * r → cj t (j + 1) a * ent z a b = 0) :
    ∃ w, Adm t w ∧ sd r (cj t j) * w = z := by
  obtain ⟨α, hα⟩ := hz.dm
  obtain ⟨β, hβ⟩ := hz.dn
  obtain ⟨γ, δ, hγ⟩ := hz.nm
  rcases Nat.mod_two_eq_zero_or_one j with hp | hp
  · have hrow : ∀ a b, a ≤ 2 * r → b ≤ 2 * r → a ≠ j + 1 → ent z a b = 0 := by
      intro a b ha hb hne
      by_cases ha2 : a ≠ 0 ∧ a % 2 = (j + 1) % 2
      · have := h2 a b (by omega) hb
        rw [cj, if_neg (by omega), if_pos (by omega)] at this
        exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr fun h => hne (ht h))
      · exact h1 a b ha hb ha2
    have hα0 : α = 0 := by
      rw [← hα (j + 3) (by omega) hj, hrow _ _ hj hj (by omega)]
    refine ⟨mkM r fun a b => if a = j then ent z (j + 1) b else if a % 2 = 0 ∧ a ≠ 0 then
      (if b = a then ent z (j + 1) j else if a = b + 1 then ent z (j + 1) (j - 1) else 0)
        else 0,
      ⟨fun a b hab => ?_, ⟨0, fun a h3 h4 => ?_⟩, ⟨ent z (j + 1) j, fun a h3 h4 h5 => ?_⟩,
        ⟨ent z (j + 1) (j - 1), 0, fun b h3 h4 => ?_⟩⟩, ent_ext fun a b ha hb => ?_⟩
    · by_cases hb : b ≤ 2 * r
      · rw [ent_mkM _ (by omega) hb]
        split_ifs with h3 h4 h5 h6
        · rcases Nat.lt_or_ge (j + 1) b with h | h
          · exact hz.tri _ _ h
          · obtain rfl : b = j + 1 := by omega
            rw [hα (j + 1) (by omega) (by omega), hα0]
        · omega
        · omega
        · rfl
        · rfl
      · exact ent_out _ (Or.inr (by omega))
    · rw [ent_mkM _ h4 h4, if_neg (by omega), if_neg (by omega)]
    · rw [ent_mkM _ h5 h5]
      by_cases h6 : a = j
      · rw [if_pos h6, h6]
      · rw [if_neg h6, if_pos ⟨h3, h4⟩, if_pos rfl]
    · rw [ent_mkM _ (by omega) h4, zero_mul, add_zero]
      by_cases h5 : b + 1 = j
      · rw [if_pos h5, ← h5, Nat.add_sub_cancel]
      · rw [if_neg h5, if_pos ⟨by omega, by omega⟩, if_neg (by omega), if_pos rfl]
    · rcases a with _ | a
      · rw [ent_sd_mul_zero _ _ hb, hrow 0 b ha hb (by omega)]
      · rw [ent_sd_mul _ _ ha hb, cj, if_pos hp]
        by_cases ha2 : a = j
        · rw [if_pos ha2, one_mul, ent_mkM _ (by omega) hb, if_pos ha2, ha2]
        · rw [if_neg ha2, zero_mul, hrow (a + 1) b ha hb (by omega)]
  · have hrow : ∀ b, b ≤ 2 * r → ent z (j + 1) b = 0 := by
      intro b hb
      have := h2 (j + 1) b (by omega) hb
      rwa [cj, if_pos (by omega), if_pos rfl, one_mul] at this
    have hβ0 : β = 0 := by
      rw [← hβ (j + 1) (by omega) (by omega) (by omega), hrow _ (by omega)]
    have hz0 : γ + δ * t j = 0 := by
      rw [← hγ j hp (by omega), hrow _ (by omega)]
    have hne : ∀ b, b ≠ j → t b - t j ≠ 0 := fun b hb =>
      sub_ne_zero.mpr fun h => hb (ht h)
    refine ⟨mkM r fun a b => if a % 2 = 1 then (if a = j then (if a = b then δ else 0) else
      ent z (a + 1) b / (t a - t j)) else 0,
      ⟨fun a b hab => ?_, ⟨δ, fun a h3 h4 => ?_⟩, ⟨0, fun a h3 h4 h5 => ?_⟩,
        ⟨0, 0, fun b h3 h4 => ?_⟩⟩, ent_ext fun a b ha hb => ?_⟩
    · by_cases hb : b ≤ 2 * r
      · rw [ent_mkM _ (by omega) hb]
        split_ifs with h3 h4 h5
        · omega
        · rfl
        · rcases Nat.lt_or_ge (a + 1) b with h | h
          · rw [hz.tri _ _ h, zero_div]
          · obtain rfl : b = a + 1 := by omega
            rw [hβ (a + 1) (by omega) (by omega) hb, hβ0, zero_div]
        · rfl
      · exact ent_out _ (Or.inr (by omega))
    · rw [ent_mkM _ h4 h4, if_pos h3]
      by_cases h5 : a = j
      · rw [if_pos h5, if_pos rfl]
      · rw [if_neg h5, hγ a h3 h4, div_eq_iff (hne a h5)]
        linear_combination hz0
    · rw [ent_mkM _ h5 h5, if_neg (by omega)]
    · rw [ent_mkM _ (by omega) h4, if_neg (by omega), zero_mul, add_zero]
    · rcases a with _ | a
      · rw [ent_sd_mul_zero _ _ hb, h1 0 b ha hb (by omega)]
      · rw [ent_sd_mul _ _ ha hb, cj, if_neg (by omega)]
        by_cases ha2 : a % 2 = 1
        · rw [if_pos ha2, ent_mkM _ (by omega) hb, if_pos ha2]
          by_cases ha3 : a = j
          · rw [ha3, sub_self, zero_mul, hrow b hb]
          · rw [if_neg ha3, mul_div_cancel₀ _ (hne a ha3)]
        · rw [if_neg ha2, zero_mul, h1 (a + 1) b ha hb (by omega)]

theorem mem_alg {t : ℕ → K} {x : Matrix (Fin (2 * r + 1)) (Fin (2 * r + 1)) K} :
    x ∈ alg r t ↔ Adm t x := Iff.rfl

/-- The idempotents. -/
def ee (r : ℕ) (t : ℕ → K) (j : ℕ) : alg r t := ⟨dg r (dj j), adm_dg t j⟩

/-- The maps of the resolution. -/
def uu (r : ℕ) (t : ℕ → K) (j : ℕ) : alg r t := ⟨sd r (cj t j), adm_sd t j⟩

theorem cj_dj (t : ℕ → K) (j b : ℕ) : cj t j b * dj j b = cj t j b := by
  unfold cj dj
  by_cases h : (b = 0 ↔ j = 0) ∧ b % 2 = j % 2
  · rw [if_pos h, mul_one]
  · rw [if_neg h, mul_zero]
    split_ifs <;> first | omega | rfl

theorem dj_cj (t : ℕ → K) (j b : ℕ) : dj (j + 1) (b + 1) * cj t j b = cj t j b := by
  unfold cj dj
  by_cases h : (b + 1 = 0 ↔ j + 1 = 0) ∧ (b + 1) % 2 = (j + 1) % 2
  · rw [if_pos h, one_mul]
  · rw [if_neg h, zero_mul]
    split_ifs <;> first | omega | rfl

theorem cj_cj (t : ℕ → K) (j b : ℕ) : cj t (j + 1) (b + 1) * cj t j b = 0 := by
  by_cases hb : b = j
  · subst hb
    rcases Nat.mod_two_eq_zero_or_one b with h | h
    · have h1 : cj t (b + 1) (b + 1) = 0 := by
        rw [cj, if_neg (by omega), if_pos (by omega), sub_self]
      rw [h1, zero_mul]
    · have h1 : cj t b b = 0 := by
        rw [cj, if_neg (by omega), if_pos h, sub_self]
      rw [h1, mul_zero]
  · rcases Nat.mod_two_eq_zero_or_one j with h | h
    · have h1 : cj t j b = 0 := by rw [cj, if_pos h, if_neg hb]
      rw [h1, mul_zero]
    · have h1 : cj t (j + 1) (b + 1) = 0 := by rw [cj, if_pos (by omega), if_neg (by omega)]
      rw [h1, zero_mul]

theorem ee_ee (t : ℕ → K) (j : ℕ) : ee r t j * ee r t j = ee r t j := by
  refine Subtype.ext (ent_ext fun a b ha hb => ?_)
  change ent (dg r (dj j) * dg r (dj j)) a b = ent (dg r (dj j)) a b
  rw [ent_mul_dg _ _ ha hb, dg, ent_mkM _ ha hb, dj]
  split_ifs <;> simp

theorem uu_ee (t : ℕ → K) (j : ℕ) : uu r t j * ee r t j = uu r t j := by
  refine Subtype.ext (ent_ext fun a b ha hb => ?_)
  change ent (sd r (cj t j) * dg r (dj j)) a b = ent (sd r (cj t j)) a b
  rw [ent_mul_dg _ _ ha hb, sd, ent_mkM _ ha hb]
  split_ifs
  · exact cj_dj t j b
  · exact zero_mul _

theorem ee_uu (t : ℕ → K) (j : ℕ) : ee r t (j + 1) * uu r t j = uu r t j := by
  refine Subtype.ext (ent_ext fun a b ha hb => ?_)
  change ent (dg r (dj (j + 1)) * sd r (cj t j)) a b = ent (sd r (cj t j)) a b
  rw [ent_dg_mul _ _ ha hb, sd, ent_mkM _ ha hb]
  split_ifs with h
  · rw [h]
    exact dj_cj t j b
  · exact mul_zero _

theorem uu_uu (t : ℕ → K) (j : ℕ) : uu r t (j + 1) * uu r t j = 0 := by
  refine Subtype.ext (ent_ext fun a b ha hb => ?_)
  change ent (sd r (cj t (j + 1)) * sd r (cj t j)) a b = ent 0 a b
  rw [ent_mul_sd _ _ ha hb, ent_zero]
  by_cases h : b + 1 ≤ 2 * r
  · rw [sd, ent_mkM _ ha h]
    split_ifs
    · exact cj_cj t j b
    · exact zero_mul _
  · rw [ent_out _ (Or.inr (by omega)), zero_mul]

theorem alg_hL {t : ℕ → K} (ht : Function.Injective t) {j : ℕ} (hj : j + 3 ≤ 2 * r)
    (x : alg r t) (h1 : x * ee r t (j + 1) = x) (h2 : x * uu r t j = 0) :
    ∃ w, w * uu r t (j + 1) = x := by
  obtain ⟨w, hw, h⟩ := exL ht hj x.2 (fun a b ha hb hn => by
      have h := congrArg (fun y : alg r t => ent y.1 a b) h1
      change ent (x.1 * dg r (dj (j + 1))) a b = ent x.1 a b at h
      rw [ent_mul_dg _ _ ha hb, dj, if_neg (by omega), mul_zero] at h
      exact h.symm) (fun a b ha hb => by
      have h := congrArg (fun y : alg r t => ent y.1 a b) h2
      change ent (x.1 * sd r (cj t j)) a b = ent 0 a b at h
      rwa [ent_mul_sd _ _ ha (by omega), ent_zero] at h)
  exact ⟨⟨w, hw⟩, Subtype.ext h⟩

theorem alg_hR {t : ℕ → K} (ht : Function.Injective t) {j : ℕ} (hj : j + 3 ≤ 2 * r)
    (z : alg r t) (h1 : ee r t (j + 1) * z = z) (h2 : uu r t (j + 1) * z = 0) :
    ∃ w, uu r t j * w = z := by
  obtain ⟨w, hw, h⟩ := exR ht hj z.2 (fun a b ha hb hn => by
      have h := congrArg (fun y : alg r t => ent y.1 a b) h1
      change ent (dg r (dj (j + 1)) * z.1) a b = ent z.1 a b at h
      rw [ent_dg_mul _ _ ha hb, dj, if_neg (by omega), zero_mul] at h
      exact h.symm) (fun a b ha hb => by
      have h := congrArg (fun y : alg r t => ent y.1 (a + 1) b) h2
      change ent (sd r (cj t (j + 1)) * z.1) (a + 1) b = ent 0 (a + 1) b at h
      rwa [ent_sd_mul _ _ ha hb, ent_zero] at h)
  exact ⟨⟨w, hw⟩, Subtype.ext h⟩

/-- A diagonal entry as a character. -/
def chi (r : ℕ) (t : ℕ → K) (p : ℕ) (hp : p ≤ 2 * r) : alg r t →+* K where
  toFun x := ent x.1 p p
  map_one' := by
    change ent (1 : Matrix _ _ K) p p = 1
    unfold ent
    rw [dif_pos ⟨by omega, by omega⟩, Matrix.one_apply_eq]
  map_mul' x y := Adm.mul_diag x.2 y.2 hp
  map_zero' := ent_zero _ _
  map_add' x y := ent_add _ _ _ _

theorem strict_pow {t : ℕ → K} {x : Matrix (Fin (2 * r + 1)) (Fin (2 * r + 1)) K}
    (hx : Adm t x) (hd : ∀ a, a ≤ 2 * r → ent x a a = 0) (k : ℕ) :
    ∀ a b, a ≤ 2 * r → b ≤ 2 * r → a < b + k → ent (x ^ k) a b = 0 := by
  induction k with
  | zero =>
    intro a b ha hb h
    rw [pow_zero]
    unfold ent
    rw [dif_pos ⟨by omega, by omega⟩, Matrix.one_apply_ne (by simp [Fin.ext_iff]; omega)]
  | succ k ih =>
    intro a b ha hb h
    rw [pow_succ, ent_mul _ _ ha hb]
    refine Finset.sum_eq_zero fun l hl => ?_
    have hl' := Finset.mem_range.mp hl
    rcases Nat.lt_or_ge a (l + k) with h1 | h1
    · rw [ih a l ha (by omega) h1, zero_mul]
    · rcases Nat.lt_or_ge l b with h2 | h2
      · rw [hx.tri l b h2, mul_zero]
      · obtain rfl : l = b := by omega
        rw [hd l hb, mul_zero]

theorem alg_count {K : Type*} [Field K] (r : ℕ) (hr : 1 ≤ r) (t : ℕ → K) :
    HasSimpleCount (alg r t) 3 := by
  have hp : ∀ i : Fin 3, (i : ℕ) ≤ 2 * r := fun i => by omega
  refine hasSimpleCount_of_surjective (L := fun _ => K)
    (RingHom.pi fun i : Fin 3 => chi r t i (hp i)) ?_ ?_
  · intro v
    let d : ℕ → K := fun a => if a = 0 then v 0 else if a % 2 = 1 then v 1 else v 2
    refine ⟨⟨dg r d, adm_dg' t d (fun a h => ?_) (fun a h h' => ?_)⟩, ?_⟩
    · have h0 : a ≠ 0 := by omega
      simp [d, h, h0]
    · simp [d, h, h']
    · funext i
      change ent (dg r d) i i = v i
      rw [dg, ent_mkM _ (hp i) (hp i), if_pos rfl]
      fin_cases i <;> simp [d]
  · intro x hx
    have h0 : ∀ i : Fin 3, ent x.1 i i = 0 := fun i => congrFun hx i
    obtain ⟨α, hα⟩ := x.2.dm
    obtain ⟨β, hβ⟩ := x.2.dn
    refine ⟨2 * r + 1, Subtype.ext ?_⟩
    change x.1 ^ (2 * r + 1) = 0
    refine ent_ext fun a b ha hb => ?_
    rw [ent_zero]
    refine strict_pow x.2 (fun c hc => ?_) _ a b ha hb (by omega)
    rcases Nat.eq_zero_or_pos c with rfl | hc0
    · exact h0 0
    · rcases Nat.mod_two_eq_zero_or_one c with h | h
      · rw [hβ c h (by omega) hc, ← hβ 2 (by omega) (by omega) (by omega)]
        exact h0 2
      · rw [hα c h hc, ← hα 1 (by omega) (by omega)]
        exact h0 1

theorem not_injective_of_idem.{u} {A : Type u} [Ring A] (e v : A) (he : e * e = e)
    (hev : e * v = v) (h1 : ∀ x, x * e = x → x * v = 0 → x = 0) (h2 : ∀ w, v * w ≠ e) :
    ¬ Injective (ModuleCat.of A A) := by
  refine not_injective_of_no_extension
    ((LinearMap.toSpanSingleton A A v) ∘ₗ (Submodule.span A {e}).subtype) ?_
    (Submodule.span A {e}).subtype ?_
  · rw [injective_iff_map_eq_zero]
    rintro ⟨x, hx⟩ h
    apply Subtype.ext
    obtain ⟨y, rfl⟩ := Submodule.mem_span_singleton.mp hx
    exact h1 (y * e) (by rw [mul_assoc, he]) h
  · rintro ⟨ψ, hψ⟩
    have h3 : ψ (e * v) = e :=
      LinearMap.congr_fun hψ ⟨e, Submodule.mem_span_singleton_self _⟩
    have h4 := ψ.map_smul v 1
    rw [smul_eq_mul, mul_one, smul_eq_mul] at h4
    rw [hev, h4] at h3
    exact h2 _ h3

theorem alg_not_injective.{u} {K : Type u} [Field K] (r : ℕ) (hr : 2 ≤ r) (t : ℕ → K)
    (ht : Function.Injective t) : ¬ Injective (ModuleCat.of (alg r t) (alg r t)) := by
  refine not_injective_of_idem (ee r t (2 * r)) (uu r t (2 * r - 1)) (ee_ee t _) ?_ ?_ ?_
  · have := ee_uu (r := r) t (2 * r - 1)
    rwa [show 2 * r - 1 + 1 = 2 * r by omega] at this
  · intro x h1 h
    obtain ⟨β, hβ⟩ := x.2.dn
    have hcol : ∀ a b, a ≤ 2 * r → b ≤ 2 * r → b ≠ 2 * r → ent x.1 a b = 0 := by
      intro a b ha hb hne
      by_cases hb2 : b ≠ 0 ∧ b % 2 = 0
      · obtain ⟨c, rfl⟩ : ∃ c, b = c + 1 := ⟨b - 1, by omega⟩
        have h' := congrArg (fun y : alg r t => ent y.1 a c) h
        change ent (x.1 * sd r (cj t (2 * r - 1))) a c = ent 0 a c at h'
        rw [ent_mul_sd _ _ ha (by omega), ent_zero, cj, if_neg (by omega),
          if_pos (by omega)] at h'
        exact (mul_eq_zero.mp h').resolve_right
          (sub_ne_zero.mpr fun h => hne (by have := ht h; omega))
      · have h' := congrArg (fun y : alg r t => ent y.1 a b) h1
        change ent (x.1 * dg r (dj (2 * r))) a b = ent x.1 a b at h'
        rw [ent_mul_dg _ _ ha hb, dj, if_neg (by omega), mul_zero] at h'
        exact h'.symm
    refine Subtype.ext (ent_ext fun a b ha hb => ?_)
    change ent x.1 a b = ent 0 a b
    rw [ent_zero]
    by_cases hb2 : b = 2 * r
    · subst hb2
      rcases Nat.lt_or_ge a (2 * r) with h2 | h2
      · exact x.2.tri _ _ h2
      · obtain rfl : a = 2 * r := by omega
        rw [hβ (2 * r) (by omega) (by omega) hb, ← hβ 2 (by omega) (by omega) (by omega)]
        exact hcol 2 2 (by omega) (by omega) (by omega)
    · exact hcol a b ha hb hb2
  · intro w h1
    have h3 := congrArg (fun y : alg r t => ent y.1 (2 * r - 1 + 1) (2 * r)) h1
    change ent (sd r (cj t (2 * r - 1)) * w.1) (2 * r - 1 + 1) (2 * r) =
      ent (dg r (dj (2 * r))) (2 * r - 1 + 1) (2 * r) at h3
    rw [ent_sd_mul _ _ (by omega) (le_refl _), cj, if_neg (by omega), if_pos (by omega), sub_self,
      zero_mul, dg, ent_mkM _ (by omega) (le_refl _), if_pos (by omega), dj,
      if_pos ⟨Iff.rfl, rfl⟩] at h3
    exact zero_ne_one h3

theorem alg_ext.{u} {K : Type u} [Field K] (r N : ℕ) (hr : N + 3 ≤ 2 * r) (t : ℕ → K)
    (ht : Function.Injective t) :
    ∃ S : ModuleCat.{u} (alg r t), Simple S ∧
      ∀ i ≤ N, Subsingleton (Abelian.Ext.{u} S (ModuleCat.of (alg r t) (alg r t)) i) := by
  let c : alg r t →+* K := chi r t 0 (Nat.zero_le _)
  letI : Module (alg r t) K := Module.compHom K c
  have hsm : ∀ (a : alg r t) (x : K), a • x = c a * x := fun _ _ => rfl
  have hcu : c (uu r t 0) = 0 := by
    change ent (sd r (cj t 0)) 0 0 = 0
    rw [sd, ent_mkM _ (Nat.zero_le _) (Nat.zero_le _), if_neg (by omega)]
  have hce : c (ee r t 0) = 1 := by
    change ent (dg r (dj 0)) 0 0 = 1
    rw [dg, ent_mkM _ (Nat.zero_le _) (Nat.zero_le _), if_pos rfl, dj, if_pos ⟨Iff.rfl, rfl⟩]
  have hcs : Function.Surjective c := fun k => ⟨algebraMap K (alg r t) k, by
    change ent (algebraMap K (Matrix (Fin (2 * r + 1)) (Fin (2 * r + 1)) K) k) 0 0 = k
    unfold ent
    rw [dif_pos ⟨by omega, by omega⟩, Matrix.algebraMap_matrix_apply, if_pos rfl]
    rfl⟩
  have hsimp : IsSimpleModule (alg r t) K := isSimpleModule_of_surjective c hcs hsm
  refine ⟨ModuleCat.of (alg r t) K, simple_of_isSimpleModule, ?_⟩
  refine chain_ext (ee r t) (uu r t) N (ee_ee t) (uu_ee t) (ee_uu t) (uu_uu t)
    (fun j hj x => alg_hL ht (by omega) x) (fun j hj z => alg_hR ht (by omega) z) K
    ((LinearMap.toSpanSingleton (alg r t) K 1) ∘ₗ (Submodule.span (alg r t) {ee r t 0}).subtype) ?_ ?_ ?_
  · intro k
    obtain ⟨a, ha⟩ := hcs k
    refine ⟨⟨a • ee r t 0, Submodule.smul_mem _ a (Submodule.mem_span_singleton_self _)⟩, ?_⟩
    change c (a * ee r t 0) * 1 = k
    rw [map_mul, hce, mul_one, mul_one, ha]
  · rintro ⟨x, hx⟩
    obtain ⟨y, rfl⟩ := Submodule.mem_span_singleton.mp hx
    rw [Submodule.mem_span_singleton]
    constructor
    · intro h
      have h' : c (y * ee r t 0) * 1 = 0 := h
      rw [mul_one] at h'
      obtain ⟨w, hw, h2⟩ := exL0 (t := t) (x := (y * ee r t 0).1) (by omega)
        (fun a b ha hb hne => by
          change ent (y.1 * dg r (dj 0)) a b = 0
          rw [ent_mul_dg _ _ ha hb, dj, if_neg (by omega), mul_zero]) h'
      exact ⟨⟨w, hw⟩, Subtype.ext h2⟩
    · rintro ⟨w, hw⟩
      change c (y • ee r t 0) * 1 = 0
      have hw' : w * uu r t 0 = y • ee r t 0 := hw
      rw [← hw', map_mul, hcu, mul_zero, zero_mul]
  · intro φ
    have h1 : uu r t 0 * φ 1 = 0 := by
      have h := φ.map_smul (uu r t 0) 1
      rw [hsm, hcu, zero_mul, map_zero] at h
      exact h.symm
    have h2 : ee r t 0 * φ 1 = φ 1 := by
      have h := φ.map_smul (ee r t 0) 1
      rw [hsm, hce, one_mul] at h
      exact h.symm
    have h3 : φ 1 = 0 := by
      refine Subtype.ext (ent_ext fun a b ha hb => ?_)
      change _ = ent 0 a b
      rw [ent_zero]
      by_cases h : a = 0
      · subst h
        have h' := congrArg (fun y : alg r t => ent y.1 (0 + 1) b) h1
        change ent (sd r (cj t 0) * (φ 1).1) (0 + 1) b = ent 0 (0 + 1) b at h'
        rwa [ent_sd_mul _ _ (by omega) hb, ent_zero, cj, if_pos rfl, if_pos rfl, one_mul] at h'
      · have h' := congrArg (fun y : alg r t => ent y.1 a b) h2
        change ent (dg r (dj 0) * (φ 1).1) a b = ent (φ 1).1 a b at h'
        rw [ent_dg_mul _ _ ha hb, dj, if_neg (by omega), zero_mul] at h'
        exact h'.symm
    refine LinearMap.ext fun k => ?_
    obtain ⟨a, ha⟩ := hcs k
    rw [show k = a • (1 : K) by rw [hsm, ha, mul_one], map_smul, h3, smul_zero,
      LinearMap.zero_apply]

end Mat

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_457538.main) := by
  refine disproof_of_family (ULift ℚ) 3 (by omega) fun N => ?_
  have ht : Function.Injective fun b : ℕ => (ULift.up (b : ℚ) : ULift ℚ) := fun a b h =>
    Nat.cast_injective (ULift.up_injective h)
  obtain ⟨S, hS, h⟩ := alg_ext (N + 2) N (by omega) _ ht
  exact ⟨alg (N + 2) _, inferInstance, inferInstance, inferInstance, S,
    alg_not_injective _ (by omega) _ ht, alg_count _ (by omega) _, hS, h⟩
