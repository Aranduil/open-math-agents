import OMAStatements.S_mo_167385

-- Credit: @evstki

open OMA.S_mo_167385

namespace OMA.P_mo_167385

open CategoryTheory Abelian Limits RingTheory.Sequence IsLocalRing Module Pointwise

theorem dep_def_note : True := trivial

section depth
universe u
variable (L : Type u) [CommRing L] [IsLocalRing L]

abbrev kap : ModuleCat.{u} L := ModuleCat.of L (L ⧸ maximalIdeal L)

def Dep (n : ℕ) (N : Type u) [AddCommGroup N] [Module L N] : Prop :=
  ∀ i < n, Subsingleton (Ext (kap L) (ModuleCat.of L N) i)

variable {L}

theorem dep_zero_mod {n : ℕ} {N : Type u} [AddCommGroup N] [Module L N] [Subsingleton N] :
    Dep L n N := by
  intro i _
  refine (subsingleton_iff_forall_eq 0).mpr fun x => ?_
  have h : (𝟙 (ModuleCat.of L N)) = 0 := by
    ext y; exact Subsingleton.elim _ _
  rw [← Ext.comp_mk₀_id x, h, Ext.mk₀_zero, Ext.comp_zero]

theorem dep_ses {n : ℕ} {A B C : Type u} [AddCommGroup A] [Module L A] [AddCommGroup B] [Module L B]
    [AddCommGroup C] [Module L C] (f : A →ₗ[L] B) (g : B →ₗ[L] C) (hf : Function.Injective f)
    (hg : Function.Surjective g) (h : Function.Exact f g) (hA : Dep L n A) (hC : Dep L n C) :
    Dep L n B := by
  intro i hi
  let S : ShortComplex (ModuleCat.{u} L) :=
    ModuleCat.shortComplexOfCompEqZero f g h.linearMap_comp_eq_zero
  have hS : S.ShortExact :=
    { exact := ModuleCat.shortComplex_exact _ h
      mono_f := (ModuleCat.mono_iff_injective _).mpr hf
      epi_g := (ModuleCat.epi_iff_surjective _).mpr hg }
  have z1 := AddCommGrpCat.isZero_of_iff_subsingleton.mpr (hA i hi)
  have z2 := AddCommGrpCat.isZero_of_iff_subsingleton.mpr (hC i hi)
  exact AddCommGrpCat.subsingleton_of_isZero <| ShortComplex.Exact.isZero_of_both_zeros
    (Ext.covariant_sequence_exact₂' (kap L) hS i) (z1.eq_zero_of_src _) (z2.eq_zero_of_tgt _)

theorem dep_equiv {n : ℕ} {A B : Type u} [AddCommGroup A] [Module L A] [AddCommGroup B] [Module L B]
    (e : A ≃ₗ[L] B) (h : Dep L n A) : Dep L n B :=
  dep_ses (C := PUnit.{u+1}) e.toLinearMap 0 e.injective (fun _ => ⟨0, Subsingleton.elim _ _⟩)
    (fun y => ⟨fun _ => ⟨e.symm y, by simp⟩, fun _ => rfl⟩) h dep_zero_mod

theorem dep_smul {n : ℕ} {N : Type u} [AddCommGroup N] [Module L N] {x : L}
    (hx : x ∈ maximalIdeal L) (reg : IsSMulRegular N x) (h : Dep L n (QuotSMulTop x N)) :
    Dep L (n + 1) N := by
  have hk : x ∈ Module.annihilator L (kap L) := by
    change x ∈ Module.annihilator L (L ⧸ maximalIdeal L)
    rwa [Ideal.annihilator_quotient]
  intro i hi
  match i with
  | 0 =>
    have : Subsingleton ((kap L) →ₗ[L] N) := by
      refine (subsingleton_iff_forall_eq 0).mpr fun f => ?_
      ext y
      apply reg
      change x • f _ = x • 0
      rw [← map_smul, Module.mem_annihilator.mp hk, map_zero, smul_zero]
    exact (Ext.addEquiv₀.trans ModuleCat.homAddEquiv).subsingleton
  | i + 1 =>
    let g := (AddCommGrpCat.ofHom ((Ext.mk₀ (ModuleCat.smulShortComplex (ModuleCat.of L N) x).f).postcomp
      (kap L) (add_zero (i + 1))))
    have mono_g : Mono g := by
      apply (Ext.covariant_sequence_exact₁' (kap L)
        (IsSMulRegular.smulShortComplex_shortExact (M := ModuleCat.of L N) reg) i (i + 1)
        rfl).mono_g ((AddCommGrpCat.isZero_of_iff_subsingleton.mpr ?_).eq_zero_of_src _)
      exact h i (by omega)
    have zero_g : g = 0 := Ext.postcomp_smul_id_eq_zero_of_mem_annihilator hk (i + 1)
    exact AddCommGrpCat.subsingleton_of_isZero (IsZero.of_mono_eq_zero _ zero_g)

theorem dep_of_reg (rs : List L) : ∀ {N : Type u} [AddCommGroup N] [Module L N],
    (∀ x ∈ rs, x ∈ maximalIdeal L) → IsWeaklyRegular N rs → Dep L rs.length N := by
  induction rs with
  | nil => intro N _ _ _ _ i hi; simp at hi
  | cons x rs ih =>
    intro N _ _ hm hr
    rw [isWeaklyRegular_cons_iff] at hr
    exact dep_smul (hm x (by simp)) hr.1 (ih (fun y hy => hm y (by simp [hy])) hr.2)

theorem reg_of_dep [IsNoetherianRing L] {n : ℕ} {N : Type u} [AddCommGroup N] [Module L N]
    [Module.Finite L N] [Nontrivial N] (h : Dep L n N) :
    ∃ rs : List L, rs.length = n ∧ (∀ x ∈ rs, x ∈ maximalIdeal L) ∧ IsRegular N rs := by
  have lt : maximalIdeal L • (⊤ : Submodule L N) < ⊤ :=
    (Submodule.top_ne_ideal_smul_of_le_jacobson_annihilator
      (maximalIdeal_le_jacobson _)).symm.lt_top
  have hs : Module.support L (kap L) = PrimeSpectrum.zeroLocus (maximalIdeal L) := by
    change Module.support L (L ⧸ maximalIdeal L) = _
    rw [Module.support_eq_zeroLocus, Ideal.annihilator_quotient]
  haveI : Module.Finite L (ModuleCat.of L N) := inferInstanceAs (Module.Finite L N)
  haveI : Module.Finite L (kap L) := inferInstanceAs (Module.Finite L (L ⧸ maximalIdeal L))
  exact ModuleCat.exists_isRegular_of_exists_subsingleton_ext (maximalIdeal L) n
    (ModuleCat.of L N) lt (kap L) hs h

theorem supportDim_ses {n : WithBot ℕ∞} {A B C : Type u} [AddCommGroup A] [Module L A]
    [AddCommGroup B] [Module L B]
    [AddCommGroup C] [Module L C] (f : A →ₗ[L] B) (g : B →ₗ[L] C) (hf : Function.Injective f)
    (hg : Function.Surjective g) (h : Function.Exact f g) (hA : supportDim L A ≤ n)
    (hC : supportDim L C ≤ n) : supportDim L B ≤ n := by
  have hs := Module.support_of_exact h hf hg
  refine iSup_le fun p => ?_
  have key : ∀ (D : Type u) [AddCommGroup D] [Module L D], p.head.1 ∈ Module.support L D →
      ((p.length : ℕ∞) : WithBot ℕ∞) ≤ supportDim L D := by
    intro D _ _ hD
    let q : LTSeries (Module.support L D) := LTSeries.mk p.length
      (fun i => ⟨(p i).1, Module.mem_support_mono (LTSeries.head_le p i) hD⟩)
      (fun i j hij => p.strictMono hij)
    exact Order.LTSeries.length_le_krullDim q
  have h0 : p.head.1 ∈ Module.support L A ∪ Module.support L C := hs ▸ p.head.2
  rcases h0 with h0 | h0
  · exact (key A h0).trans hA
  · exact (key C h0).trans hC

end depth

section cm
universe u
variable {R : Type u} [CommRing R] (P : Ideal R) [P.IsPrime]

def CMn (n : ℕ) (N : Type u) [AddCommGroup N] [Module R N] : Prop :=
  Dep (Localization.AtPrime P) n (LocalizedModule P.primeCompl N) ∧
    supportDim (Localization.AtPrime P) (LocalizedModule P.primeCompl N) ≤ (n : ℕ∞)

variable {P}

noncomputable abbrev lm {A B : Type u} [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    (P : Ideal R) [P.IsPrime] (f : A →ₗ[R] B) :
    LocalizedModule P.primeCompl A →ₗ[Localization.AtPrime P] LocalizedModule P.primeCompl B :=
  LocalizedModule.map P.primeCompl f

theorem lm_mk {A B : Type u} [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    (f : A →ₗ[R] B) (a : A) (s : P.primeCompl) :
    lm P f (LocalizedModule.mk a s) = LocalizedModule.mk (f a) s := by
  simp [lm, LocalizedModule.map_mk]

theorem lm_inj {A B : Type u} [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    (f : A →ₗ[R] B) (hf : Function.Injective f) : Function.Injective (lm P f) :=
  LocalizedModule.map_injective P.primeCompl f hf

theorem lm_surj {A B : Type u} [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    (f : A →ₗ[R] B) (hf : Function.Surjective f) : Function.Surjective (lm P f) :=
  LocalizedModule.map_surjective P.primeCompl f hf

theorem lm_exact {A B C : Type u} [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    [AddCommGroup C] [Module R C]
    (f : A →ₗ[R] B) (g : B →ₗ[R] C) (h : Function.Exact f g) :
    Function.Exact (lm P f) (lm P g) :=
  LocalizedModule.map_exact P.primeCompl f g h

theorem CMn_ses {n : ℕ} {A B C : Type u} [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    [AddCommGroup C] [Module R C] (f : A →ₗ[R] B) (g : B →ₗ[R] C) (hf : Function.Injective f)
    (hg : Function.Surjective g) (h : Function.Exact f g) (hA : CMn P n A) (hC : CMn P n C) :
    CMn P n B :=
  ⟨dep_ses (lm P f) (lm P g) (lm_inj f hf) (lm_surj g hg) (lm_exact f g h) hA.1 hC.1,
   supportDim_ses (lm P f) (lm P g) (lm_inj f hf) (lm_surj g hg) (lm_exact f g h) hA.2 hC.2⟩

theorem CMn_zero {n : ℕ} {N : Type u} [AddCommGroup N] [Module R N]
    (h : ∀ y : N, ∃ s ∈ P.primeCompl, s • y = 0) : CMn P n N := by
  haveI : Subsingleton (LocalizedModule P.primeCompl N) :=
    LocalizedModule.subsingleton_iff.mpr h
  exact ⟨dep_zero_mod, by rw [supportDim_eq_bot_of_subsingleton]; exact bot_le⟩

theorem CMn_congr {n : ℕ} {A B : Type u} [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    (e : LocalizedModule P.primeCompl A ≃ₗ[Localization.AtPrime P] LocalizedModule P.primeCompl B)
    (h : CMn P n A) : CMn P n B :=
  ⟨dep_equiv e h.1, by rw [← supportDim_eq_of_equiv e]; exact h.2⟩

noncomputable def lmEquiv {A B : Type u} [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    (f : A →ₗ[R] B) (hf : Function.Injective f)
    (h : ∀ b : B, ∃ s ∈ P.primeCompl, ∃ a, f a = s • b) :
    LocalizedModule P.primeCompl A ≃ₗ[Localization.AtPrime P] LocalizedModule P.primeCompl B :=
  LinearEquiv.ofBijective (lm P f) ⟨lm_inj f hf, by
    intro y
    induction y using LocalizedModule.induction_on with
    | _ b t =>
      obtain ⟨s, hs, a, ha⟩ := h b
      refine ⟨LocalizedModule.mk a (⟨s, hs⟩ * t), ?_⟩
      rw [lm_mk, ha]
      exact LocalizedModule.mk_cancel_common_left ⟨s, hs⟩ t b⟩

theorem CMn_equiv {n : ℕ} {A B : Type u} [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    (e : A ≃ₗ[R] B) (h : CMn P n A) : CMn P n B :=
  CMn_congr (lmEquiv e.toLinearMap e.injective
    (fun b => ⟨1, P.primeCompl.one_mem, e.symm b, by simp⟩)) h

theorem CMn_smul {n : ℕ} {N Q : Type u} [AddCommGroup N] [Module R N] [AddCommGroup Q] [Module R Q]
    [Module.Finite R N] [IsNoetherianRing R]
    {x : R} (hx : x ∈ P) (hreg : ∀ y : N, x • y = 0 → y = 0) (g : N →ₗ[R] Q)
    (hg : Function.Surjective g) (hker : ∀ y, g y = 0 ↔ ∃ z, x • z = y) (h : CMn P n Q) :
    CMn P (n + 1) N := by
  set x' := algebraMap R (Localization.AtPrime P) x with hx'
  have hxm : x' ∈ maximalIdeal (Localization.AtPrime P) :=
    (IsLocalization.AtPrime.to_map_mem_maximal_iff (Localization.AtPrime P) P x).mpr hx
  let m : N →ₗ[R] N := LinearMap.lsmul R N x
  have hmap : ∀ y, lm P m y = x' • y := by
    intro y
    induction y using LocalizedModule.induction_on with
    | _ b t =>
      rw [lm_mk, hx', algebraMap_smul, LocalizedModule.smul'_mk]; rfl
  have hinj : Function.Injective (lm P m) := lm_inj m (by
    rw [injective_iff_map_eq_zero]; exact hreg)
  have hreg' : IsSMulRegular (LocalizedModule P.primeCompl N) x' := by
    intro a b hab
    apply hinj
    rw [hmap, hmap]; exact hab
  have hex : Function.Exact (lm P m) (lm P g) := lm_exact m g (fun y => by
    rw [hker]; rfl)
  have hk : x' • (⊤ : Submodule (Localization.AtPrime P) (LocalizedModule P.primeCompl N))
      = LinearMap.ker (lm P g) := by
    ext y
    rw [Submodule.mem_smul_pointwise_iff_exists, LinearMap.mem_ker, hex y]
    constructor
    · rintro ⟨z, -, hz⟩; exact ⟨z, by rw [hmap, hz]⟩
    · rintro ⟨z, hz⟩; exact ⟨z, trivial, by rw [← hmap, hz]⟩
  let e : QuotSMulTop x' (LocalizedModule P.primeCompl N) ≃ₗ[Localization.AtPrime P]
      LocalizedModule P.primeCompl Q :=
    (Submodule.quotEquivOfEq _ _ hk).trans
      (LinearMap.quotKerEquivOfSurjective (lm P g) (lm_surj g hg))
  haveI : Module.Finite (Localization.AtPrime P) (LocalizedModule P.primeCompl N) :=
    Module.Finite.of_isLocalizedModule P.primeCompl (LocalizedModule.mkLinearMap P.primeCompl N)
  refine ⟨dep_smul hxm hreg' (dep_equiv e.symm h.1), ?_⟩
  refine (supportDim_le_supportDim_quotSMulTop_succ hxm).trans ?_
  rw [supportDim_eq_of_equiv e]
  have := add_le_add_left h.2 (1 : WithBot ℕ∞)
  push_cast
  first
  | exact this
  | exact add_le_add h.2 le_rfl

/-- final extraction -/
theorem cm_of_CMn [IsNoetherianRing R] {n : ℕ} (h : CMn P n R) :
    ∃ rs : List (Localization.AtPrime P),
        (∀ x ∈ rs, x ∈ IsLocalRing.maximalIdeal (Localization.AtPrime P)) ∧
          RingTheory.Sequence.IsRegular (Localization.AtPrime P) rs ∧
          ringKrullDim (Localization.AtPrime P) = (rs.length : WithBot ℕ∞) := by
  let e : LocalizedModule P.primeCompl R ≃ₗ[Localization.AtPrime P] Localization.AtPrime P :=
    (IsLocalizedModule.iso P.primeCompl
      (Algebra.linearMap R (Localization.AtPrime P))).extendScalarsOfIsLocalization P.primeCompl _
  have h1 := dep_equiv e h.1
  have h2 := h.2
  rw [supportDim_eq_of_equiv e, supportDim_self_eq_ringKrullDim] at h2
  obtain ⟨rs, hl, hm, hr⟩ := reg_of_dep h1
  refine ⟨rs, hm, hr, le_antisymm (hl ▸ h2) ?_⟩
  have := ringKrullDim_add_length_eq_ringKrullDim_of_isRegular rs hr
  rw [← this]
  haveI : Nontrivial (Localization.AtPrime P ⧸ Ideal.ofList rs) := by
    apply Ideal.Quotient.nontrivial_iff.mpr
    intro htop
    apply hr.top_ne_smul
    rw [htop]; simp
  have h0 : (0 : WithBot ℕ∞) ≤ ringKrullDim (Localization.AtPrime P ⧸ Ideal.ofList rs) :=
    ringKrullDim_nonneg_of_nontrivial
  calc (rs.length : WithBot ℕ∞) = 0 + rs.length := (zero_add _).symm
    _ ≤ _ := by gcongr

end cm
section base
universe u v w

theorem isCM_equiv {A : Type u} {B : Type v} [CommRing A] [CommRing B] (e : A ≃+* B)
    (h : IsCohenMacaulay A) : IsCohenMacaulay B := by
  have := h.1
  refine ⟨isNoetherianRing_of_ringEquiv A e, fun p hp => ?_⟩
  obtain ⟨rs, hm, hr, hd⟩ := h.2 (p.comap e)
  let f : Localization.AtPrime (p.comap e) ≃+* Localization.AtPrime p :=
    IsLocalization.ringEquivOfRingEquiv
      (Localization.AtPrime (p.comap e)) (Localization.AtPrime p) e (e.map_primeCompl_comap_eq p)
  refine ⟨rs.map f, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    have := hm y hy
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at this ⊢
    rwa [MulEquiv.isUnit_map]
  · refine (AddEquiv.isRegular_congr (e := f.toAddEquiv) (as := rs) (bs := rs.map f) ?_).mp hr
    rw [List.forall₂_map_right_iff, List.forall₂_same]
    intro r _ x
    exact map_mul f r x
  · rw [← ringKrullDim_eq_of_ringEquiv f, hd, List.length_map]

/-- change of presentation of the local ring -/
theorem cm_local_equiv {A : Type u} {B : Type v} [CommRing A] [CommRing B] [IsLocalRing A]
    [IsLocalRing B] (f : A ≃+* B)
    (h : ∃ rs : List A, (∀ x ∈ rs, x ∈ maximalIdeal A) ∧ IsRegular A rs ∧
      ringKrullDim A = (rs.length : WithBot ℕ∞)) :
    ∃ rs : List B, (∀ x ∈ rs, x ∈ maximalIdeal B) ∧ IsRegular B rs ∧
      ringKrullDim B = (rs.length : WithBot ℕ∞) := by
  obtain ⟨rs, hm, hr, hd⟩ := h
  refine ⟨rs.map f, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    have := hm y hy
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at this ⊢
    rwa [MulEquiv.isUnit_map]
  · refine (AddEquiv.isRegular_congr (e := f.toAddEquiv) (as := rs) (bs := rs.map f) ?_).mp hr
    rw [List.forall₂_map_right_iff, List.forall₂_same]
    intro r _ x
    exact map_mul f r x
  · rw [← ringKrullDim_eq_of_ringEquiv f, hd, List.length_map]

theorem isCM_localization {A : Type u} {B : Type v} [CommRing A] [CommRing B] [Algebra A B]
    (S : Submonoid A) [IsLocalization S B] (h : IsCohenMacaulay A) : IsCohenMacaulay B := by
  have := h.1
  refine ⟨IsLocalization.isNoetherianRing S B inferInstance, fun p hp => ?_⟩
  have h1 := h.2 (p.under A)
  have : IsLocalization.AtPrime (Localization.AtPrime p) (p.under A) :=
    IsLocalization.isLocalization_isLocalization_atPrime_isLocalization S
      (Localization.AtPrime p) p
  exact cm_local_equiv (IsLocalization.algEquiv (p.under A).primeCompl
    (Localization.AtPrime (p.under A)) (Localization.AtPrime p)).toRingEquiv h1

theorem isCM_dedekind (k : Type u) [CommRing k] [IsDedekindDomain k] : IsCohenMacaulay k := by
  refine ⟨inferInstance, fun p hp => ?_⟩
  by_cases hb : p = ⊥
  · have hf : IsField (Localization.AtPrime p) := by
      simp [isField_iff_maximalIdeal_eq, ← Localization.AtPrime.map_eq_maximalIdeal, hb]
    refine ⟨[], by simp, IsRegular.nil _ _, ?_⟩
    rw [ringKrullDim_eq_zero_of_isField hf]; simp
  · have := IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain
      k hb (Localization.AtPrime p)
    obtain ⟨w, hw⟩ := IsDiscreteValuationRing.exists_irreducible (Localization.AtPrime p)
    have hwm : w ∈ maximalIdeal (Localization.AtPrime p) := hw.not_isUnit
    refine ⟨[w], by simpa using hwm, ?_, ?_⟩
    · apply IsRegular.of_isWeaklyRegular_of_mem_maximalIdeal _ (by simpa using hwm)
      rw [isWeaklyRegular_singleton_iff]
      intro a b hab
      exact mul_left_cancel₀ hw.ne_zero hab
    · rw [IsPrincipalIdealRing.ringKrullDim_eq_one _
        (IsDiscreteValuationRing.not_isField _)]
      simp

theorem height_le_of_integral {A : Type u} {B : Type v} [CommRing A] [CommRing B] [Algebra A B]
    [Algebra.IsIntegral A B] (Q : Ideal B) [Q.IsPrime] : Q.height ≤ (Q.under A).height := by
  let f : PrimeSpectrum B → PrimeSpectrum A := fun x => ⟨x.asIdeal.under A, inferInstance⟩
  have hf : StrictMono f := by
    intro x y hxy
    exact Ideal.IsIntegral.comap_lt_comap (R := A) hxy
  have h1 := Order.height_le_height_apply_of_strictMono f hf ⟨Q, inferInstance⟩
  rw [← PrimeSpectrum.height_eq_orderHeight, ← PrimeSpectrum.height_eq_orderHeight] at h1
  exact h1

theorem flat_lift {A : Type u} {B : Type v} [CommRing A] [CommRing B] [Algebra A B]
    [Module.Flat A B] [IsNoetherianRing B] (h : IsCohenMacaulay A) (Q : Ideal B) [Q.IsPrime] :
    ∃ rs : List (Localization.AtPrime Q), (∀ x ∈ rs, x ∈ maximalIdeal (Localization.AtPrime Q)) ∧
      IsRegular (Localization.AtPrime Q) rs ∧ (Q.under A).height = (rs.length : ℕ∞) := by
  obtain ⟨rs, hm, hr, hd⟩ := h.2 (Q.under A)
  let f := Localization.localRingHom (Q.under A) Q (algebraMap A B) rfl
  have hf : f.Flat := RingHom.Flat.localRingHom
    ((RingHom.flat_algebraMap_iff).mpr inferInstance) Q (Q.under A) rfl
  let _ : Algebra (Localization.AtPrime (Q.under A)) (Localization.AtPrime Q) := f.toAlgebra
  have : Module.Flat (Localization.AtPrime (Q.under A)) (Localization.AtPrime Q) := hf
  have hmm : ∀ x ∈ rs.map (algebraMap (Localization.AtPrime (Q.under A)) (Localization.AtPrime Q)),
      x ∈ maximalIdeal (Localization.AtPrime Q) := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    have := hm y hy
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at this ⊢
    intro hu
    exact this ((Localization.isLocalHom_localRingHom (Q.under A) Q (algebraMap A B) rfl).map_nonunit
      y hu)
  refine ⟨rs.map (algebraMap _ (Localization.AtPrime Q)), hmm,
    IsRegular.of_isWeaklyRegular_of_mem_maximalIdeal _ hmm
      (IsWeaklyRegular.of_flat hr.toIsWeaklyRegular), ?_⟩
  rw [IsLocalization.AtPrime.ringKrullDim_eq_height (Q.under A)] at hd
  rw [List.length_map]
  exact_mod_cast hd

theorem isCM_finite_flat {A : Type u} {B : Type v} [CommRing A] [CommRing B] [Algebra A B]
    [Module.Flat A B] [Module.Finite A B] (h : IsCohenMacaulay A) : IsCohenMacaulay B := by
  have := h.1
  have hN : IsNoetherianRing B := IsNoetherianRing.of_finite A B
  refine ⟨hN, fun Q hQ => ?_⟩
  obtain ⟨rs, hm, hr, hd⟩ := flat_lift h Q
  refine ⟨rs, hm, hr, le_antisymm ?_ ?_⟩
  · rw [IsLocalization.AtPrime.ringKrullDim_eq_height Q]
    have := height_le_of_integral (A := A) Q
    rw [hd] at this
    exact_mod_cast this
  · have := ringKrullDim_add_length_eq_ringKrullDim_of_isRegular rs hr
    rw [← this]
    have : Nontrivial (Localization.AtPrime Q ⧸ Ideal.ofList rs) := by
      apply Ideal.Quotient.nontrivial_iff.mpr
      intro htop
      apply hr.top_ne_smul
      rw [htop]; simp
    have h0 : (0 : WithBot ℕ∞) ≤ ringKrullDim (Localization.AtPrime Q ⧸ Ideal.ofList rs) :=
      ringKrullDim_nonneg_of_nontrivial
    calc (rs.length : WithBot ℕ∞) = 0 + rs.length := (zero_add _).symm
      _ ≤ _ := by gcongr

open Polynomial in
/-- local version for polynomial rings: a prime over the maximal ideal -/
theorem poly_local {A : Type u} [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
    (h : ∃ rs : List A, (∀ x ∈ rs, x ∈ maximalIdeal A) ∧ IsRegular A rs ∧
      ringKrullDim A = (rs.length : WithBot ℕ∞)) (Q : Ideal A[X]) [Q.IsPrime]
    (hQ : Q.comap C = maximalIdeal A) :
    ∃ rs : List (Localization.AtPrime Q), (∀ x ∈ rs, x ∈ maximalIdeal (Localization.AtPrime Q)) ∧
      IsRegular (Localization.AtPrime Q) rs ∧
      ringKrullDim (Localization.AtPrime Q) = (rs.length : WithBot ℕ∞) := by
  obtain ⟨rs, hm, hr, hd⟩ := h
  have hlo : Q.LiesOver (maximalIdeal A) := ⟨hQ.symm⟩
  have hform := Ideal.height_eq_height_add_of_liesOver_of_hasGoingDown (maximalIdeal A) Q
  rw [← IsLocalRing.maximalIdeal_height_eq_ringKrullDim] at hd
  have hd' : (maximalIdeal A).height = (rs.length : ℕ∞) := by exact_mod_cast hd
  have hwr : IsWeaklyRegular A[X] (rs.map (algebraMap A A[X])) :=
    IsWeaklyRegular.of_flat hr.toIsWeaklyRegular
  have hmem : ∀ x ∈ rs.map (algebraMap A A[X]), x ∈ Q := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    have := hm y hy
    rw [← hQ] at this
    exact this
  have hle : (maximalIdeal A).map (algebraMap A A[X]) ≤ Q := by
    rw [Ideal.map_le_iff_le_comap]; exact hQ.ge
  have fin : ∀ rs' : List A[X], (∀ x ∈ rs', x ∈ Q) → IsWeaklyRegular A[X] rs' →
      Q.height ≤ (rs'.length : ℕ∞) →
      ∃ rs : List (Localization.AtPrime Q),
      (∀ x ∈ rs, x ∈ maximalIdeal (Localization.AtPrime Q)) ∧
      IsRegular (Localization.AtPrime Q) rs ∧
      ringKrullDim (Localization.AtPrime Q) = (rs.length : WithBot ℕ∞) := by
    intro rs' h1 h2 h3
    have hreg := h2.isRegular_of_isLocalization_of_mem (Localization.AtPrime Q) Q h1
    refine ⟨rs'.map (algebraMap A[X] (Localization.AtPrime Q)), ?_, hreg, le_antisymm ?_ ?_⟩
    · intro x hx
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
      exact (IsLocalization.AtPrime.to_map_mem_maximal_iff _ Q y).mpr (h1 y hy)
    · rw [IsLocalization.AtPrime.ringKrullDim_eq_height Q, List.length_map]
      exact_mod_cast h3
    · have := ringKrullDim_add_length_eq_ringKrullDim_of_isRegular _ hreg
      rw [← this]
      have : Nontrivial (Localization.AtPrime Q ⧸
          Ideal.ofList (rs'.map (algebraMap A[X] (Localization.AtPrime Q)))) := by
        apply Ideal.Quotient.nontrivial_iff.mpr
        intro htop
        apply hreg.top_ne_smul
        rw [htop]; simp
      have h0 := ringKrullDim_nonneg_of_nontrivial (R := (Localization.AtPrime Q ⧸
          Ideal.ofList (rs'.map (algebraMap A[X] (Localization.AtPrime Q)))))
      calc ((rs'.map (algebraMap A[X] (Localization.AtPrime Q))).length : WithBot ℕ∞)
          = 0 + (rs'.map (algebraMap A[X] (Localization.AtPrime Q))).length := (zero_add _).symm
        _ ≤ _ := by gcongr
  by_cases heq : Q ≤ (maximalIdeal A).map (algebraMap A A[X])
  · have hQe : Q = (maximalIdeal A).map (algebraMap A A[X]) := le_antisymm heq hle
    refine fin _ hmem hwr ?_
    have h0 : (Q.map (Ideal.Quotient.mk <| (maximalIdeal A).map (algebraMap A A[X]))).height = 0 := by
      have hb : Q.map (Ideal.Quotient.mk <| (maximalIdeal A).map (algebraMap A A[X])) = ⊥ := by
        rw [Ideal.map_eq_bot_iff_le_ker, Ideal.mk_ker]; exact heq
      have hp : ((maximalIdeal A).map (algebraMap A A[X])).IsPrime := hQe ▸ inferInstance
      rw [hb]
      exact Ideal.height_bot
    rw [hform, h0, add_zero, hd', List.length_map]
  · obtain ⟨f, hfQ, hf⟩ := SetLike.not_le_iff_exists.mp heq
    refine fin (rs.map (algebraMap A A[X]) ++ [f]) ?_ ?_ ?_
    · intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · exact hmem x hx
      · rw [List.mem_singleton.mp hx]; exact hfQ
    · rw [isWeaklyRegular_append_iff]
      refine ⟨hwr, ?_⟩
      rw [isWeaklyRegular_singleton_iff]
      -- a coefficient of `f` is a unit
      have hc : ∃ n, IsUnit (f.coeff n) := by
        by_contra hno
        push Not at hno
        apply hf
        rw [Polynomial.algebraMap_eq, Ideal.mem_map_C_iff]
        intro n
        exact hno n
      obtain ⟨n, hn⟩ := hc
      set I := Ideal.ofList rs with hI
      have hIe : Ideal.ofList (rs.map (algebraMap A A[X])) • (⊤ : Submodule A[X] A[X])
          = I.map C := by
        rw [← Ideal.map_ofList]; simp [hI, Polynomial.algebraMap_eq]
      have hnz : (f.map (Ideal.Quotient.mk I)) ∈ nonZeroDivisors (A ⧸ I)[X] := by
        rw [Polynomial.mem_nonZeroDivisors_iff]
        intro a ha
        have h1 : (a • (f.map (Ideal.Quotient.mk I))).coeff n = 0 := by rw [ha]; simp
        rw [Polynomial.coeff_smul, Polynomial.coeff_map, smul_eq_mul] at h1
        exact (hn.map (Ideal.Quotient.mk I)).mul_left_eq_zero.mp h1
      have key : ∀ g : A[X], f * g ∈ I.map C → g ∈ I.map C := by
        intro g hg
        have h2 : ∀ q : A[X], q ∈ I.map C ↔ q.map (Ideal.Quotient.mk I) = 0 := by
          intro q
          rw [Ideal.mem_map_C_iff, Polynomial.ext_iff]
          simp [Polynomial.coeff_map, Ideal.Quotient.eq_zero_iff_mem]
        rw [h2, Polynomial.map_mul] at hg
        rw [h2]
        exact (mul_left_mem_nonZeroDivisors_eq_zero_iff hnz).mp hg
      rw [isSMulRegular_iff_right_eq_zero_of_smul]
      intro y hy
      obtain ⟨g, rfl⟩ := Submodule.Quotient.mk_surjective _ y
      rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, hIe] at hy
      rw [Submodule.Quotient.mk_eq_zero, hIe]
      exact key g hy
    · rw [hform, hd', List.length_append, List.length_map, List.length_singleton]
      push_cast
      gcongr
      let e : (A[X] ⧸ ((maximalIdeal A).map (algebraMap A A[X]))) ≃+* (A ⧸ maximalIdeal A)[X] :=
        (Ideal.polynomialQuotientEquivQuotientPolynomial (maximalIdeal A)).symm
      let _ : Field (A ⧸ maximalIdeal A) := Ideal.Quotient.field _
      have hne : Q.map (Ideal.Quotient.mk <| (maximalIdeal A).map (algebraMap A A[X])) ≠ ⊤ := by
        have := Ideal.map_isPrime_of_surjective (f := Ideal.Quotient.mk <|
          (maximalIdeal A).map (algebraMap A A[X])) Ideal.Quotient.mk_surjective (I := Q)
          (by rw [Ideal.mk_ker]; exact hle)
        exact this.ne_top
      have h4 := Ideal.height_le_ringKrullDim_of_ne_top hne
      rw [ringKrullDim_eq_of_ringEquiv e, Polynomial.ringKrullDim_of_isNoetherianRing,
        ringKrullDim_eq_zero_of_field, zero_add] at h4
      exact_mod_cast h4

open Polynomial in
theorem isCM_poly {A : Type u} [CommRing A] (h : IsCohenMacaulay A) : IsCohenMacaulay A[X] := by
  have := h.1
  refine ⟨inferInstance, fun p hp => ?_⟩
  let q := p.comap C
  let S := (Localization.AtPrime q)[X]
  let pc := Submonoid.map Polynomial.C.toMonoidHom q.primeCompl
  let : Algebra A[X] S := algebra A (Localization.AtPrime q)
  have : IsLocalization pc S := Polynomial.isLocalization _ _
  let pS := p.map (algebraMap A[X] S)
  have disj : Disjoint (pc : Set A[X]) (p : Set A[X]) := by
    simpa [pc, q] using! Set.disjoint_image_left.mpr
      (Set.disjoint_compl_left_iff_subset.mpr (fun _ a ↦ a))
  have : pS.IsPrime := IsLocalization.isPrime_of_isPrime_disjoint pc _ _ ‹_› disj
  have : IsLocalization.AtPrime (Localization.AtPrime pS) p := by
    convert IsLocalization.isLocalization_isLocalization_atPrime_isLocalization pc
      (Localization.AtPrime pS) pS
    exact (IsLocalization.under_map_of_isPrime_disjoint pc _ ‹_› disj).symm
  have eq : Ideal.comap C pS = maximalIdeal (Localization.AtPrime q) := by
    rw [← IsLocalization.map_under q.primeCompl _ (Ideal.comap C pS),
      ← IsLocalization.map_under q.primeCompl _ (maximalIdeal (Localization.AtPrime q))]
    simp only [Ideal.comap_comap, S, pS]
    rw [← Polynomial.algebraMap_eq (R := Localization.AtPrime q),
      ← IsScalarTower.algebraMap_eq A (Localization.AtPrime q) (Localization.AtPrime q)[X],
      IsScalarTower.algebraMap_eq A A[X] (Localization.AtPrime q)[X], ← Ideal.comap_comap,
      ← Ideal.under_def A[X], IsLocalization.under_map_of_isPrime_disjoint pc _ ‹_› disj]
    simp [q, IsLocalization.AtPrime.under_maximalIdeal (Localization.AtPrime q) q]
  have h1 := poly_local (h.2 q) pS eq
  exact cm_local_equiv (IsLocalization.algEquiv p.primeCompl
    (Localization.AtPrime pS) (Localization.AtPrime p)).toRingEquiv h1

/-- groups whose group rings preserve CM -/
def GG (E : Type) [AddCommGroup E] : Prop :=
  ∀ (A : Type u) [CommRing A], IsCohenMacaulay A → IsCohenMacaulay (AddMonoidAlgebra A E)

theorem GG_int : GG.{u} ℤ := by
  intro A _ h
  exact isCM_localization (B := LaurentPolynomial A)
    (Submonoid.powers (Polynomial.X : Polynomial A)) (isCM_poly h)

theorem GG_finite (E : Type) [AddCommGroup E] [Finite E] : GG.{u} E := by
  intro A _ h
  have : Module.Finite A (AddMonoidAlgebra A E) :=
    Module.Finite.equiv (AddMonoidAlgebra.coeffLinearEquiv A).symm
  have : Module.Free A (AddMonoidAlgebra A E) :=
    Module.Free.of_equiv (AddMonoidAlgebra.coeffLinearEquiv A).symm
  exact isCM_finite_flat h

theorem GG_equiv {E F : Type} [AddCommGroup E] [AddCommGroup F] (e : E ≃+ F) (h : GG.{u} E) :
    GG.{u} F := by
  intro A _ hA
  exact isCM_equiv (AddMonoidAlgebra.domCongr A A e).toRingEquiv (h A hA)

theorem GG_prod {E F : Type} [AddCommGroup E] [AddCommGroup F] (h : GG.{u} E) (h' : GG.{u} F) :
    GG.{u} (E × F) := by
  intro A _ hA
  exact isCM_equiv (AddMonoidAlgebra.curryAlgEquiv A).symm.toRingEquiv (h _ (h' A hA))

theorem GG_pow : ∀ n : ℕ, GG.{u} (Fin n → ℤ)
  | 0 => GG_finite _
  | n + 1 => GG_equiv
      ({ (Fin.consEquiv (fun _ : Fin (n + 1) => ℤ)) with
          map_add' := by
            intro x y
            funext i
            refine Fin.cases ?_ (fun j => ?_) i <;> simp [Fin.consEquiv] } :
        ℤ × (Fin n → ℤ) ≃+ (Fin (n + 1) → ℤ))
      (GG_prod GG_int (GG_pow n))

theorem isCM_group (k : Type u) [CommRing k] (hk : IsCohenMacaulay k) (E : Type v)
    [AddCommGroup E] [AddGroup.FG E] : IsCohenMacaulay (AddMonoidAlgebra k E) := by
  obtain ⟨n, ι, _, p, hp, e, ⟨f⟩⟩ := AddCommGroup.equiv_free_prod_directSum_zmod E
  have : ∀ i, NeZero (p i ^ e i) := fun i => ⟨pow_ne_zero _ (hp i).ne_zero⟩
  classical
  have hfin : Finite (DirectSum ι fun i => ZMod (p i ^ e i)) :=
    Finite.of_equiv _ (DirectSum.addEquivProd (fun i => ZMod (p i ^ e i))).symm.toEquiv
  have h1 : GG.{u} ((Fin n →₀ ℤ) × (DirectSum ι fun i => ZMod (p i ^ e i))) :=
    GG_prod (GG_equiv (Finsupp.linearEquivFunOnFinite ℤ ℤ (Fin n)).symm.toAddEquiv (GG_pow n))
      (GG_finite _)
  exact isCM_equiv (AddMonoidAlgebra.domCongr k k f.symm).toRingEquiv (h1 k hk)

end base
section comb
universe w
variable {G : Type w} [AddCommGroup G]

def Cset (M : AddSubmonoid G) (H : AddSubgroup G) (u : G) (N : ℕ) : Set G :=
  {m | m ∈ H ∧ N • m - u ∈ M}

structure FD (M : AddSubmonoid G) (H : AddSubgroup G) (J : Finset (G →+ ℤ)) (v : G) : Prop where
  cut : ∀ m ∈ H, (m ∈ M ↔ ∀ σ ∈ J, 0 ≤ σ m)
  vH : v ∈ H
  vpos : ∀ σ ∈ J, 0 < σ v
  face : ∀ m ∈ M, ∀ m' ∈ M, m + m' ∈ H → m ∈ H

def Irr (H : AddSubgroup G) (J : Finset (G →+ ℤ)) : Prop :=
  ∀ σ ∈ J, ∃ w ∈ H, σ w < 0 ∧ ∀ τ ∈ J, τ ≠ σ → 0 ≤ τ w

variable {M : AddSubmonoid G}

theorem exists_irr {H : AddSubgroup G} {v : G} : ∀ {J : Finset (G →+ ℤ)}, FD M H J v →
    ∃ J', FD M H J' v ∧ Irr H J' := by
  classical
  intro J
  induction J using Finset.strongInduction with
  | H J ih =>
    intro h
    by_cases hi : Irr H J
    · exact ⟨J, h, hi⟩
    · unfold Irr at hi
      push Not at hi
      obtain ⟨σ, hσ, hw⟩ := hi
      refine ih (J.erase σ) (Finset.erase_ssubset hσ) ⟨?_, h.vH, ?_, h.face⟩
      · intro m hm
        rw [h.cut m hm]
        constructor
        · intro h1 τ hτ; exact h1 τ (Finset.mem_of_mem_erase hτ)
        · intro h1 τ hτ
          by_cases hts : τ = σ
          · subst hts
            by_contra hneg
            obtain ⟨ρ, hρ, hρn, hρ'⟩ := hw m hm (not_le.mp hneg)
            exact absurd (h1 ρ (Finset.mem_erase.mpr ⟨hρn, hρ⟩)) (not_le.mpr hρ')
          · exact h1 τ (Finset.mem_erase.mpr ⟨hts, hτ⟩)
      · intro τ hτ; exact h.vpos τ (Finset.mem_of_mem_erase hτ)

theorem facet_point {H : AddSubgroup G} {v : G} {J : Finset (G →+ ℤ)} (h : FD M H J v)
    (hi : Irr H J) {σ : G →+ ℤ} (hσ : σ ∈ J) :
    ∃ p ∈ H, σ p = 0 ∧ ∀ τ ∈ J, τ ≠ σ → 0 < τ p := by
  obtain ⟨w, hw, hneg, hpos⟩ := hi σ hσ
  refine ⟨(-σ w) • v + (σ v) • w, H.add_mem (H.zsmul_mem h.vH _) (H.zsmul_mem hw _), ?_, ?_⟩
  · simp only [map_add, map_zsmul, smul_eq_mul]; ring
  · intro τ hτ hne
    simp only [map_add, map_zsmul, smul_eq_mul]
    have h1 := h.vpos τ hτ
    have h2 := h.vpos σ hσ
    have h3 := hpos τ hτ hne
    have : 0 < (-σ w) * τ v := mul_pos (by omega) h1
    have : 0 ≤ σ v * τ w := mul_nonneg h2.le h3
    omega

theorem facet_FD [DecidableEq (G →+ ℤ)] {H : AddSubgroup G} {v : G} {J : Finset (G →+ ℤ)} (h : FD M H J v)
    (hi : Irr H J) {σ : G →+ ℤ} (hσ : σ ∈ J) :
    ∃ p, FD M (H ⊓ σ.ker) (J.erase σ) p := by
  obtain ⟨p, hp, h0, hpos⟩ := facet_point h hi hσ
  refine ⟨p, ?_, ⟨hp, h0⟩, ?_, ?_⟩
  · rintro m ⟨hm, hm0⟩
    have hm0' : σ m = 0 := hm0
    rw [h.cut m hm]
    constructor
    · intro h1 τ hτ; exact h1 τ (Finset.mem_of_mem_erase hτ)
    · intro h1 τ hτ
      by_cases hts : τ = σ
      · rw [hts, hm0']
      · exact h1 τ (Finset.mem_erase.mpr ⟨hts, hτ⟩)
  · intro τ hτ
    exact hpos τ (Finset.mem_of_mem_erase hτ) (Finset.ne_of_mem_erase hτ)
  · intro m hm m' hm' hmm
    have h1 := h.face m hm m' hm' hmm.1
    have h2 := h.face m' hm' m hm (by rw [add_comm]; exact hmm.1)
    have h3 : σ (m + m') = 0 := hmm.2
    rw [map_add] at h3
    have h4 := (h.cut m h1).mp hm σ hσ
    have h5 := (h.cut m' h2).mp hm' σ hσ
    exact ⟨h1, show σ m = 0 by omega⟩

theorem finrank_facet [AddGroup.FG G] {H : AddSubgroup G} {σ : G →+ ℤ} {w : G} (hw : w ∈ H)
    (hσ : σ w ≠ 0) : finrank ℤ ↥(H ⊓ σ.ker) + 1 = finrank ℤ H := by
  have : Module.Finite ℤ G := Module.Finite.iff_addGroup_fg.mpr inferInstance
  have : Module.Finite ℤ H := inferInstanceAs (Module.Finite ℤ (AddSubgroup.toIntSubmodule H))
  let f : H →ₗ[ℤ] ℤ := (σ.comp H.subtype).toIntLinearMap
  have h1 := Submodule.finrank_quotient_add_finrank (LinearMap.ker f)
  have h2 : finrank ℤ (H ⧸ LinearMap.ker f) = finrank ℤ (LinearMap.range f) :=
    f.quotKerEquivRange.finrank_eq
  have h3 : finrank ℤ (LinearMap.range f) = 1 := by
    apply le_antisymm
    · exact (Submodule.finrank_le _).trans (by simp)
    · rw [Submodule.one_le_finrank_iff]
      intro hb
      apply hσ
      have : f ⟨w, hw⟩ ∈ LinearMap.range f := ⟨_, rfl⟩
      rw [hb] at this
      exact this
  let e : ↥(H ⊓ σ.ker) ≃+ LinearMap.ker f :=
    { toFun := fun x => ⟨⟨x.1, x.2.1⟩, x.2.2⟩
      invFun := fun x => ⟨x.1.1, x.1.2, x.2⟩
      left_inv := fun x => rfl
      right_inv := fun x => rfl
      map_add' := fun x y => rfl }
  rw [e.toIntLinearEquiv.finrank_eq, ← h1, h2, h3, add_comm]

theorem bd {ι : Type*} (s : Finset ι) (f : ι → ℤ) : ∃ W : ℤ, 0 ≤ W ∧ ∀ x ∈ s, |f x| ≤ W :=
  ⟨∑ x ∈ s, |f x|, Finset.sum_nonneg fun _ _ => abs_nonneg _,
    fun _ hx => Finset.single_le_sum (f := fun x => |f x|) (fun _ _ => abs_nonneg _) hx⟩

theorem exists_avoid {H : AddSubgroup G} {ι : Type*} (s : Finset ι) (f : ι → (G →+ ℤ))
    (h : ∀ i ∈ s, ∃ z ∈ H, f i z ≠ 0) : ∃ w ∈ H, ∀ i ∈ s, f i w ≠ 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, H.zero_mem, by simp⟩
  | insert a s ha ih =>
    obtain ⟨w, hw, hw'⟩ := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    obtain ⟨z, hz, hz'⟩ := h a (Finset.mem_insert_self _ _)
    obtain ⟨W, hW0, hW⟩ := bd (insert a s) (fun i => f i z)
    have key : ∀ i ∈ insert a s, f i w ≠ 0 → (W + 1) * f i w + f i z ≠ 0 := by
      intro i hi hne h0
      have h1 := hW i hi
      have h2 : |(W + 1) * f i w| = |f i z| := by
        rw [eq_neg_of_add_eq_zero_left h0, abs_neg]
      rw [abs_mul, abs_of_pos (by omega : 0 < W + 1)] at h2
      have h3 : 1 ≤ |f i w| := Int.one_le_abs hne
      nlinarith
    refine ⟨(W + 1) • w + z, H.add_mem (H.zsmul_mem hw _) hz, ?_⟩
    intro i hi
    rw [map_add, map_zsmul, smul_eq_mul]
    rcases Finset.mem_insert.mp hi with rfl | hi'
    · by_cases h0 : f i w = 0
      · rw [h0]; simpa using hz'
      · exact key i hi h0
    · exact key i hi (hw' i hi')

theorem exists_generic {H : AddSubgroup G} {v : G} {J : Finset (G →+ ℤ)} (h : FD M H J v)
    (hi : Irr H J) {u0 : G} (hu0 : u0 ∈ H) {N0 : ℕ} (hN0 : 0 < N0) :
    ∃ u ∈ H, ∃ N : ℕ, 0 < N ∧ Cset M H u N = Cset M H u0 N0 ∧ (∀ σ ∈ J, σ v ≤ N) ∧
      ∀ σ ∈ J, ∀ τ ∈ J, σ ≠ τ → ∀ z : ℤ, σ v * τ v ≤ |τ v * σ u - σ v * τ u - N * z| := by
  classical
  let I := (J ×ˢ J).filter (fun q => q.1 ≠ q.2)
  let lam : (G →+ ℤ) × (G →+ ℤ) → (G →+ ℤ) := fun q => (q.2 v) • q.1 - (q.1 v) • q.2
  have hlam : ∀ q x, lam q x = q.2 v * q.1 x - q.1 v * q.2 x := by
    intro q x; simp [lam]
  obtain ⟨w0, hw0, hw0'⟩ := exists_avoid (H := H) I lam (by
    rintro ⟨σ, τ⟩ hq
    simp only [I, Finset.mem_filter, Finset.mem_product] at hq
    obtain ⟨p, hp, h0, hpos⟩ := facet_point h hi hq.1.1
    refine ⟨p, hp, ?_⟩
    rw [hlam]
    simp only [h0]
    have h1 := hpos τ hq.1.2 (Ne.symm hq.2)
    have h2 := h.vpos σ hq.1.1
    have : 0 < σ v * τ p := mul_pos h2 h1
    omega)
  obtain ⟨B, hB0, hB⟩ := bd (J ×ˢ J) (fun q => q.1 v * q.2 v)
  let w := B • w0
  have hwH : w ∈ H := H.zsmul_mem hw0 _
  obtain ⟨W1, hW10, hW1⟩ := bd J (fun σ => σ w)
  obtain ⟨W2, hW20, hW2⟩ := bd I (fun q => lam q w)
  obtain ⟨V, hV0, hV⟩ := bd J (fun σ => σ v)
  obtain ⟨L, hL⟩ : ∃ L : ℤ, L = B + W2 + W1 * V + W1 + V + 1 := ⟨_, rfl⟩
  have hWV : 0 ≤ W1 * V := mul_nonneg hW10 hV0
  have hLpos : 0 < L := by omega
  obtain ⟨l, rfl⟩ := Int.eq_ofNat_of_zero_le hLpos.le
  have hl : 0 < l := by exact_mod_cast hLpos
  let u := (l : ℤ) • u0 - W1 • v + w
  have hu : ∀ σ : G →+ ℤ, σ u = l * σ u0 - W1 * σ v + σ w := by
    intro σ; simp [u]
  have hN1 : (1 : ℤ) ≤ N0 := by exact_mod_cast hN0
  refine ⟨u, H.add_mem (H.sub_mem (H.zsmul_mem hu0 _) (H.zsmul_mem h.vH _)) hwH, l * N0,
    Nat.mul_pos hl hN0, ?_, ?_, ?_⟩
  · ext m
    simp only [Cset, Set.mem_setOf_eq]
    refine and_congr_right fun hm => ?_
    have huH : u ∈ H := H.add_mem (H.sub_mem (H.zsmul_mem hu0 _) (H.zsmul_mem h.vH _)) hwH
    rw [h.cut _ (H.sub_mem (H.nsmul_mem hm _) huH), h.cut _ (H.sub_mem (H.nsmul_mem hm _) hu0)]
    refine forall₂_congr fun σ hσ => ?_
    rw [map_sub, map_sub, map_nsmul, map_nsmul, hu]
    have h1 := h.vpos σ hσ
    have h2 := abs_le.mp (hW1 σ hσ)
    have h3 := (abs_le.mp (hV σ hσ)).2
    simp only [nsmul_eq_mul, Nat.cast_mul]
    have e1 : (l : ℤ) * N0 * σ m - (l * σ u0 - W1 * σ v + σ w)
        = l * (N0 * σ m - σ u0) + (W1 * σ v - σ w) := by ring
    rw [e1]
    have c1 : 0 ≤ W1 * σ v - σ w := by nlinarith
    have c2 : W1 * σ v - σ w < l := by
      have : W1 * σ v ≤ W1 * V := mul_le_mul_of_nonneg_left h3 hW10
      omega
    constructor
    · intro h4
      by_contra h5
      have : N0 * σ m - σ u0 ≤ -1 := by omega
      nlinarith
    · intro h4
      have : 0 ≤ (l : ℤ) * (N0 * σ m - σ u0) := mul_nonneg (by omega) h4
      omega
  · intro σ hσ
    have h3 := (abs_le.mp (hV σ hσ)).2
    push_cast
    nlinarith
  · intro σ hσ τ hτ hne z
    have hq : (σ, τ) ∈ I := by simp [I, hσ, hτ, hne]
    have b1 : σ v * τ v ≤ B := (abs_le.mp (hB (σ, τ) (by simp [hσ, hτ]))).2
    have b2 := hW2 _ hq
    have b3 : B ≤ |lam (σ, τ) w| := by
      have : lam (σ, τ) w = B * lam (σ, τ) w0 := by simp only [w, map_zsmul, smul_eq_mul]
      rw [this, abs_mul, abs_of_nonneg hB0]
      have := Int.one_le_abs (hw0' _ hq)
      nlinarith
    have e : τ v * σ u - σ v * τ u - ((l * N0 : ℕ) : ℤ) * z
        = l * (τ v * σ u0 - σ v * τ u0 - N0 * z) + lam (σ, τ) w := by
      rw [hu, hu, hlam]; push_cast; ring
    rw [e]
    generalize lam (σ, τ) w = t at b2 b3 ⊢
    generalize τ v * σ u0 - σ v * τ u0 - N0 * z = y
    refine b1.trans ?_
    by_cases hy : y = 0
    · simpa [hy] using b3
    · have h5 : 1 ≤ |y| := Int.one_le_abs hy
      have h6 : |(l : ℤ) * y| = l * |y| := by rw [abs_mul, abs_of_pos hLpos]
      have h7 : |(l : ℤ) * y| - |t| ≤ |l * y + t| := by
        have := abs_sub_abs_le_abs_sub ((l : ℤ) * y) (-t)
        rwa [abs_neg, sub_neg_eq_add] at this
      have h8 : (l : ℤ) ≤ l * |y| := by nlinarith
      omega

theorem layer {H : AddSubgroup G} {v : G} {J : Finset (G →+ ℤ)} (h : FD M H J v)
    {u : G} (hu : u ∈ H) {N : ℕ} (hN : 0 < N) (hNv : ∀ σ ∈ J, σ v ≤ N)
    (hgen : ∀ σ ∈ J, ∀ τ ∈ J, σ ≠ τ → ∀ z : ℤ, σ v * τ v ≤ |τ v * σ u - σ v * τ u - N * z|)
    (s : ℕ) :
    (Cset M H (u + s • v) N \ Cset M H (u + (s + 1) • v) N = ∅) ∨
    ∃ σ ∈ J, ∃ g ∈ H, ∃ u' ∈ H ⊓ σ.ker, ∃ N' : ℕ, 0 < N' ∧
      ∀ m, m ∈ Cset M H (u + s • v) N \ Cset M H (u + (s + 1) • v) N ↔
        m - g ∈ Cset M (H ⊓ σ.ker) u' N' := by
  rcases Set.eq_empty_or_nonempty (Cset M H (u + s • v) N \ Cset M H (u + (s + 1) • v) N)
    with he | ⟨m0, hm0⟩
  · exact Or.inl he
  right
  let y : G → G := fun m => N • m - (u + s • v)
  have hyH : ∀ m ∈ H, y m ∈ H := fun m hm =>
    H.sub_mem (H.nsmul_mem hm _) (H.add_mem hu (H.nsmul_mem h.vH _))
  have hys : ∀ (σ : G →+ ℤ) m, σ (y m) = N * σ m - σ u - s * σ v := by
    intro σ m; simp only [y, map_sub, map_add, map_nsmul, nsmul_eq_mul]; ring
  have hy2 : ∀ m, N • m - (u + (s + 1) • v) = y m - v := by
    intro m; simp only [y, add_smul, one_smul]; abel
  have hL : ∀ m, m ∈ Cset M H (u + s • v) N \ Cset M H (u + (s + 1) • v) N ↔
      m ∈ H ∧ y m ∈ M ∧ y m - v ∉ M := by
    intro m
    simp only [Cset, Set.mem_diff, Set.mem_setOf_eq, hy2]
    constructor
    · rintro ⟨⟨a, b⟩, c⟩; exact ⟨a, b, fun d => c ⟨a, d⟩⟩
    · rintro ⟨a, b, c⟩; exact ⟨⟨a, b⟩, fun d => c d.2⟩
  have hex : ∀ m ∈ H, y m ∈ M → y m - v ∉ M → ∃ σ ∈ J, σ (y m) < σ v := by
    intro m hm h1 h2
    rw [h.cut _ (H.sub_mem (hyH m hm) h.vH)] at h2
    push Not at h2
    obtain ⟨σ, hσ, h3⟩ := h2
    rw [map_sub] at h3
    exact ⟨σ, hσ, by omega⟩
  obtain ⟨m0H, m01, m02⟩ := (hL m0).mp hm0
  obtain ⟨σ, hσ, hσ0⟩ := hex m0 m0H m01 m02
  have hcv := h.vpos σ hσ
  have hr0 := (h.cut _ (hyH m0 m0H)).mp m01 σ hσ
  -- no other facet
  have huniq : ∀ m ∈ H, y m ∈ M → ∀ τ ∈ J, τ ≠ σ → τ v ≤ τ (y m) := by
    intro m hm h1 τ hτ hne
    by_contra hlt
    push Not at hlt
    have a1 := (h.cut _ (hyH m hm)).mp h1 τ hτ
    have a2 := h.vpos τ hτ
    have a3 := hgen σ hσ τ hτ (Ne.symm hne) (τ v * σ m0 - σ v * τ m)
    have e : τ v * σ u - σ v * τ u - N * (τ v * σ m0 - σ v * τ m)
        = σ v * τ (y m) - τ v * σ (y m0) := by
      rw [hys, hys]; ring
    rw [e] at a3
    have b1 : 0 ≤ σ v * τ (y m) := mul_nonneg hcv.le a1
    have b2 : 0 ≤ τ v * σ (y m0) := mul_nonneg a2.le hr0
    have b3 : σ v * τ (y m) < σ v * τ v := mul_lt_mul_of_pos_left hlt hcv
    have b4 : τ v * σ (y m0) < σ v * τ v := by
      rw [mul_comm (σ v)]; exact mul_lt_mul_of_pos_left hσ0 a2
    have : |σ v * τ (y m) - τ v * σ (y m0)| < σ v * τ v := by
      rw [abs_lt]; constructor <;> omega
    omega
  obtain ⟨c, hc⟩ := Int.eq_ofNat_of_zero_le hcv.le
  have hc0 : 0 < c := by
    have : (0 : ℤ) < c := by rw [← hc]; exact hcv
    exact_mod_cast this
  set r := σ (y m0) with hr
  have hu'H : r • v - c • y m0 ∈ H := H.sub_mem (H.zsmul_mem h.vH _) (H.nsmul_mem (hyH m0 m0H) _)
  refine ⟨σ, hσ, m0, m0H, r • v - c • y m0, ⟨hu'H, ?_⟩, c * N, Nat.mul_pos hc0 hN, ?_⟩
  · change σ (r • v - c • y m0) = 0
    rw [map_sub, map_zsmul, map_nsmul, ← hr, hc]; simp [mul_comm]
  intro m
  have hkey : (c * N) • (m - m0) - (r • v - c • y m0) = c • y m - r • v := by
    simp only [y, mul_smul, smul_sub]; abel
  rw [hL]
  simp only [Cset, Set.mem_setOf_eq, hkey]
  have hval : ∀ τ : G →+ ℤ, τ (c • y m - r • v) = c * τ (y m) - r * τ v := by
    intro τ; simp
  constructor
  · rintro ⟨hm, h1, h2⟩
    obtain ⟨τ, hτ, hlt⟩ := hex m hm h1 h2
    have hts : τ = σ := by
      by_contra hne
      exact absurd (huniq m hm h1 τ hτ hne) (not_le.mpr hlt)
    subst hts
    have a1 := (h.cut _ (hyH m hm)).mp h1 τ hτ
    have e1 := hys τ m
    have e2 := hys τ m0
    have a4 := hNv τ hτ
    have hmm : τ m = τ m0 := by
      have b : |(N : ℤ) * (τ m - τ m0)| < N := by
        have : (N : ℤ) * (τ m - τ m0) = τ (y m) - τ (y m0) := by rw [e1, e2]; ring
        rw [this, abs_lt]; constructor <;> omega
      rw [abs_mul, Nat.abs_cast] at b
      have hNp : (0 : ℤ) < N := by exact_mod_cast hN
      have b2 : |τ m - τ m0| < 1 := by nlinarith
      have := Int.abs_lt_one_iff.mp b2
      omega
    have hrm : τ (y m) = r := by rw [hr, e1, e2, hmm]
    refine ⟨⟨H.sub_mem hm m0H, ?_⟩, ?_⟩
    · change τ (m - m0) = 0
      rw [map_sub, hmm, sub_self]
    · rw [h.cut _ (H.sub_mem (H.nsmul_mem (hyH m hm) _) (H.zsmul_mem h.vH _))]
      intro ρ hρ
      rw [hval]
      by_cases hne : ρ = τ
      · subst hne
        rw [hrm, hc]; exact le_of_eq (by ring)
      · have a5 := huniq m hm h1 ρ hρ hne
        have a6 := h.vpos ρ hρ
        have a7 : r < c := by rw [← hc]; exact hσ0
        have a8 : (0 : ℤ) < c := by exact_mod_cast hc0
        nlinarith
  · rintro ⟨⟨hmH, hker⟩, h1⟩
    have hker' : σ (m - m0) = 0 := hker
    have hm : m ∈ H := by have := H.add_mem hmH m0H; simpa using this
    rw [map_sub] at hker'
    have e1 := hys σ m
    have e2 := hys σ m0
    have hrm : σ (y m) = r := by rw [hr, e1, e2, show σ m = σ m0 by omega]
    rw [h.cut _ (H.sub_mem (H.nsmul_mem (hyH m hm) _) (H.zsmul_mem h.vH _))] at h1
    refine ⟨hm, ?_, ?_⟩
    · rw [h.cut _ (hyH m hm)]
      intro ρ hρ
      by_cases hne : ρ = σ
      · rw [hne, hrm]; exact hr0
      · have a5 := h1 ρ hρ
        rw [hval] at a5
        have a6 := h.vpos ρ hρ
        have a8 : (0 : ℤ) < c := by exact_mod_cast hc0
        by_contra hlt
        push Not at hlt
        have : (c : ℤ) * ρ (y m) < 0 := mul_neg_of_pos_of_neg a8 hlt
        have : 0 ≤ r * ρ v := mul_nonneg hr0 a6.le
        omega
    · intro hM
      have := (h.cut _ (H.sub_mem (hyH m hm) h.vH)).mp hM σ hσ
      rw [map_sub, hrm] at this
      omega

/-- Weyl's theorem over the integers -/
theorem weyl [AddGroup.FG G] (S : Finset G) : ∃ J : Finset (G →+ ℤ), ∀ x : G,
    (∀ σ ∈ J, 0 ≤ σ x) ↔ ∃ N : ℕ, 0 < N ∧ N • x ∈ AddSubmonoid.closure (S : Set G) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    obtain ⟨n, ι, _, p, hp, e, ⟨f⟩⟩ := AddCommGroup.equiv_free_prod_directSum_zmod G
    have : ∀ i, NeZero (p i ^ e i) := fun i => ⟨pow_ne_zero _ (hp i).ne_zero⟩
    have hfin : Finite (DirectSum ι fun i => ZMod (p i ^ e i)) :=
      Finite.of_equiv _ (DirectSum.addEquivProd (fun i => ZMod (p i ^ e i))).symm.toEquiv
    let co : Fin n → (G →+ ℤ) := fun i =>
      ((Finsupp.applyAddHom i).comp (AddMonoidHom.fst _ _)).comp f.toAddMonoidHom
    have hco : ∀ i x, co i x = (f x).1 i := fun i x => rfl
    refine ⟨Finset.univ.image co ∪ Finset.univ.image (fun i => -co i), fun x => ?_⟩
    constructor
    · intro h
      have h0 : (f x).1 = 0 := by
        ext i
        have h1 := h (co i) (by simp)
        have h2 := h (-co i) (by simp)
        rw [AddMonoidHom.neg_apply] at h2
        rw [hco] at h1 h2
        simp only [Finsupp.coe_zero, Pi.zero_apply]
        omega
      refine ⟨Nat.card (DirectSum ι fun i => ZMod (p i ^ e i)), Nat.card_pos, ?_⟩
      have : Nat.card (DirectSum ι fun i => ZMod (p i ^ e i)) • x = 0 := by
        apply f.injective
        rw [map_nsmul, map_zero]
        ext1
        · simp [h0]
        · simp only [Prod.smul_snd, Prod.snd_zero]
          exact card_nsmul_eq_zero'
      rw [this]; exact zero_mem _
    · rintro ⟨N, hN, h⟩ σ hσ
      have h0 : N • x = 0 := by simpa using h
      have h1 : ∀ τ : G →+ ℤ, τ x = 0 := by
        intro τ
        have := congrArg τ h0
        rw [map_nsmul, map_zero, nsmul_eq_mul] at this
        rcases mul_eq_zero.mp this with h | h
        · have : N = 0 := by exact_mod_cast h
          omega
        · exact h
      rw [h1]
  | insert g S hg ih =>
    obtain ⟨J, hJ⟩ := ih
    have hmem : ∀ x, x ∈ AddSubmonoid.closure ((insert g S : Finset G) : Set G) ↔
        ∃ n : ℕ, ∃ c ∈ AddSubmonoid.closure (S : Set G), n • g + c = x := by
      intro x
      rw [Finset.coe_insert, Set.insert_eq, AddSubmonoid.closure_union, AddSubmonoid.mem_sup]
      constructor
      · rintro ⟨a, ha, c, hc, rfl⟩
        obtain ⟨n, rfl⟩ := AddSubmonoid.mem_closure_singleton.mp ha
        exact ⟨n, c, hc, rfl⟩
      · rintro ⟨n, c, hc, rfl⟩
        exact ⟨n • g, AddSubmonoid.mem_closure_singleton.mpr ⟨n, rfl⟩, c, hc, rfl⟩
    let J1 := J.filter (fun σ => 0 ≤ σ g)
    let J2 := ((J ×ˢ J).filter (fun q => 0 < q.1 g ∧ q.2 g < 0)).image
      (fun q => (q.1 g) • q.2 - (q.2 g) • q.1)
    refine ⟨J1 ∪ J2, fun x => ?_⟩
    constructor
    · intro h
      have h1 : ∀ σ ∈ J, 0 ≤ σ g → 0 ≤ σ x := fun σ hσ hs =>
        h σ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hσ, hs⟩))
      have h2 : ∀ σ ∈ J, ∀ τ ∈ J, 0 < σ g → τ g < 0 → 0 ≤ σ g * τ x - τ g * σ x := by
        intro σ hσ τ hτ a b
        have := h ((σ g) • τ - (τ g) • σ) (Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨(σ, τ), by simp [hσ, hτ, a, b], rfl⟩))
        simpa using this
      have key : ∃ a t : ℕ, 0 < a ∧ ∀ ρ ∈ J, 0 ≤ a * ρ x - t * ρ g := by
        by_cases hall : ∀ τ ∈ J, 0 ≤ τ x
        · exact ⟨1, 0, one_pos, fun ρ hρ => by simpa using hall ρ hρ⟩
        · push Not at hall
          obtain ⟨τ0, hτ0, hneg⟩ := hall
          have hT : (J.filter (fun τ => τ x < 0)).Nonempty :=
            ⟨τ0, Finset.mem_filter.mpr ⟨hτ0, hneg⟩⟩
          obtain ⟨τ, hτ, hmax⟩ := Finset.exists_max_image _
            (fun τ : G →+ ℤ => (τ x : ℚ) / (τ g)) hT
          rw [Finset.mem_filter] at hτ
          have hgneg : ∀ ρ ∈ J, ρ x < 0 → ρ g < 0 := by
            intro ρ hρ hx
            by_contra hh
            exact absurd (h1 ρ hρ (not_lt.mp hh)) (not_le.mpr hx)
          have htg := hgneg τ hτ.1 hτ.2
          refine ⟨(-τ g).toNat, (-τ x).toNat, by omega, fun ρ hρ => ?_⟩
          rw [Int.toNat_of_nonneg (by omega), Int.toNat_of_nonneg (by have := hτ.2; omega)]
          have hτx := hτ.2
          rcases lt_trichotomy (ρ g) 0 with hg0 | hg0 | hg0
          · by_cases hx : ρ x < 0
            · have h3 := hmax ρ (Finset.mem_filter.mpr ⟨hρ, hx⟩)
              have q1 : (ρ g : ℚ) < 0 := by exact_mod_cast hg0
              have q2 : (τ g : ℚ) < 0 := by exact_mod_cast htg
              have h4 : (ρ x : ℚ) * τ g ≤ τ x * ρ g := by
                rw [← neg_div_neg_eq, ← neg_div_neg_eq (τ x : ℚ),
                  div_le_div_iff₀ (by linarith) (by linarith)] at h3
                linarith
              have h5 : ρ x * τ g ≤ τ x * ρ g := by exact_mod_cast h4
              linarith
            · push Not at hx
              have : 0 ≤ (-τ g) * ρ x := mul_nonneg (by omega) hx
              have : 0 < (-τ x) * (-ρ g) := mul_pos (by omega) (by omega)
              linarith
          · rw [hg0]
            have := h1 ρ hρ hg0.ge
            have : 0 ≤ (-τ g) * ρ x := mul_nonneg (by omega) this
            linarith
          · have := h2 ρ hρ τ hτ.1 hg0 htg
            linarith
      obtain ⟨a, t, ha, hat⟩ := key
      obtain ⟨N, hN, hNm⟩ := (hJ (a • x - t • g)).mp (by
        intro σ hσ
        have := hat σ hσ
        simpa using this)
      refine ⟨N * a, Nat.mul_pos hN ha, (hmem _).mpr ⟨N * t, _, hNm, ?_⟩⟩
      simp only [mul_smul, smul_sub]; abel
    · rintro ⟨N, hN, h⟩
      obtain ⟨n, c, hc, hx⟩ := (hmem _).mp h
      have hcJ : ∀ σ ∈ J, 0 ≤ σ c := (hJ c).mpr ⟨1, one_pos, by simpa using hc⟩
      have hxs : ∀ σ : G →+ ℤ, (N : ℤ) * σ x = n * σ g + σ c := by
        intro σ
        have := congrArg σ hx
        simpa using this.symm
      have hNp : (0 : ℤ) < N := by exact_mod_cast hN
      intro ρ hρ
      rcases Finset.mem_union.mp hρ with hρ | hρ
      · obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hρ
        have : 0 ≤ (N : ℤ) * ρ x := by
          rw [hxs]; exact add_nonneg (mul_nonneg (by omega) h2) (hcJ ρ h1)
        exact nonneg_of_mul_nonneg_right this hNp
      · obtain ⟨⟨σ, τ⟩, hq, rfl⟩ := Finset.mem_image.mp hρ
        simp only [Finset.mem_filter, Finset.mem_product] at hq
        obtain ⟨⟨hσ, hτ⟩, hs, ht⟩ := hq
        have e : (N : ℤ) * ((σ g) • τ - (τ g) • σ) x = σ g * τ c - τ g * σ c := by
          have a1 := hxs σ
          have a2 := hxs τ
          simp only [AddMonoidHom.sub_apply, AddMonoidHom.smul_apply, smul_eq_mul]
          linear_combination σ g * a2 - τ g * a1
        have : 0 ≤ (N : ℤ) * ((σ g) • τ - (τ g) • σ) x := by
          rw [e]
          have := mul_nonneg hs.le (hcJ τ hτ)
          have := mul_nonneg (by omega : 0 ≤ - τ g) (hcJ σ hσ)
          linarith
        exact nonneg_of_mul_nonneg_right this hNp

theorem exists_top_FD [AddGroup.FG G] (S : Finset G) (hS : AddSubmonoid.closure (S : Set G) = M)
    (hgp : AddSubgroup.closure (M : Set G) = ⊤)
    (hsat : ∀ (x : G) (n : ℕ), 0 < n → n • x ∈ M → x ∈ M) : ∃ J v, FD M ⊤ J v := by
  classical
  obtain ⟨J, hJ⟩ := weyl S
  have hcut : ∀ x, x ∈ M ↔ ∀ σ ∈ J, 0 ≤ σ x := by
    intro x
    rw [hJ, hS]
    exact ⟨fun h => ⟨1, one_pos, by simpa using h⟩, fun ⟨N, hN, h⟩ => hsat x N hN h⟩
  have hSM : ∀ g ∈ S, g ∈ M := fun g hg => hS ▸ AddSubmonoid.subset_closure hg
  refine ⟨J.erase 0, ∑ g ∈ S, g, ?_, trivial, ?_, fun _ _ _ _ _ => trivial⟩
  · intro m _
    rw [hcut]
    constructor
    · intro h σ hσ; exact h σ (Finset.mem_of_mem_erase hσ)
    · intro h σ hσ
      by_cases h0 : σ = 0
      · simp [h0]
      · exact h σ (Finset.mem_erase.mpr ⟨h0, hσ⟩)
  · intro σ hσ
    obtain ⟨hne, hσ⟩ := Finset.mem_erase.mp hσ
    rw [map_sum]
    have hnn : ∀ g ∈ S, 0 ≤ σ g := fun g hg => (hcut g).mp (hSM g hg) σ hσ
    refine lt_of_le_of_ne (Finset.sum_nonneg hnn) fun h0 => hne ?_
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp h0.symm
    have h2 : (M : Set G) ⊆ σ.ker := by
      rw [← hS]
      have : AddSubmonoid.closure (S : Set G) ≤ σ.ker.toAddSubmonoid :=
        AddSubmonoid.closure_le.mpr fun g hg => h1 g hg
      exact this
    have h3 : (⊤ : AddSubgroup G) ≤ σ.ker := hgp ▸ (AddSubgroup.closure_le _).mpr h2
    ext x
    exact h3 (AddSubgroup.mem_top x)

end comb
section baseabs
universe u

theorem base_abs {R B : Type u} [CommRing R] [IsNoetherianRing R] [CommRing B] [Algebra R B]
    (P : Ideal R) [P.IsPrime] (e : R) (he : e ∉ P) (heu : IsUnit (algebraMap R B e))
    (K1 : ∀ y : B, ∃ (r : R) (j : ℕ), algebraMap R B r = (algebraMap R B e) ^ j * y)
    (K2 : ∀ r : R, algebraMap R B r = 0 → r ∈ P)
    (hCM : IsCohenMacaulay B) : ∃ b, CMn P b B := by
  have hej : ∀ j : ℕ, e ^ j ∉ P := fun j h => he (Ideal.IsPrime.mem_of_pow_mem inferInstance j h)
  have hK2 : ∀ r s : R, algebraMap R B r = algebraMap R B s → s ∈ P → r ∈ P := by
    intro r s h hs
    have := K2 (r - s) (by rw [map_sub, h, sub_self])
    have := P.add_mem this hs
    simpa using this
  let P' : Ideal B :=
    { carrier := {y | ∃ r ∈ P, ∃ j : ℕ, algebraMap R B r = (algebraMap R B e) ^ j * y}
      zero_mem' := ⟨0, P.zero_mem, 0, by simp⟩
      add_mem' := by
        rintro y z ⟨r, hr, j, h⟩ ⟨r', hr', j', h'⟩
        refine ⟨e ^ j' * r + e ^ j * r', P.add_mem (P.mul_mem_left _ hr) (P.mul_mem_left _ hr'),
          j + j', ?_⟩
        rw [map_add, map_mul, map_mul, h, h', map_pow, map_pow]; ring
      smul_mem' := by
        rintro z y ⟨r, hr, j, h⟩
        obtain ⟨t, i, ht⟩ := K1 z
        refine ⟨t * r, P.mul_mem_left _ hr, i + j, ?_⟩
        rw [map_mul, h, ht, smul_eq_mul]; ring }
  have hP' : ∀ y, y ∈ P' ↔ ∃ r ∈ P, ∃ j : ℕ, algebraMap R B r = (algebraMap R B e) ^ j * y :=
    fun y => Iff.rfl
  have hcom : ∀ r : R, algebraMap R B r ∈ P' ↔ r ∈ P := by
    intro r
    constructor
    · rintro ⟨s, hs, j, h⟩
      rw [← map_pow, ← map_mul] at h
      have := hK2 _ _ h.symm hs
      exact (Ideal.IsPrime.mem_or_mem inferInstance this).resolve_left (hej j)
    · intro h; exact ⟨r, h, 0, by simp⟩
  have hun : ∀ (j : ℕ) y, (algebraMap R B e) ^ j * y ∈ P' → y ∈ P' := by
    rintro j y ⟨r, hr, i, h⟩
    exact ⟨r, hr, i + j, by rw [h]; ring⟩
  have hprime : P'.IsPrime := by
    refine ⟨fun h => ?_, ?_⟩
    · have : algebraMap R B 1 ∈ P' := by rw [h]; trivial
      exact (Ideal.IsPrime.ne_top (I := P) inferInstance) ((Ideal.eq_top_iff_one _).mpr ((hcom 1).mp this))
    · intro y z hyz
      obtain ⟨r, i, hr⟩ := K1 y
      obtain ⟨t, j, ht⟩ := K1 z
      have : algebraMap R B (r * t) ∈ P' := by
        rw [map_mul, hr, ht]
        have : algebraMap R B e ^ i * y * (algebraMap R B e ^ j * z)
          = (algebraMap R B e ^ i * algebraMap R B e ^ j) * (y * z) := by ring
        rw [this]; exact P'.mul_mem_left _ hyz
      rcases Ideal.IsPrime.mem_or_mem inferInstance ((hcom _).mp this) with h | h
      · left; exact hun i y (hr ▸ (hcom r).mpr h)
      · right; exact hun j z (ht ▸ (hcom t).mpr h)
  let B' := Localization.AtPrime P'
  have hcomap : P = P'.comap (algebraMap R B) := by ext r; exact (hcom r).symm
  -- denominators from R
  have hden : ∀ t : B, t ∉ P' → ∃ s ∉ P, ∃ j, algebraMap R B s = (algebraMap R B e) ^ j * t := by
    intro t ht
    obtain ⟨s, j, hs⟩ := K1 t
    exact ⟨s, fun h => ht (hun j t (hs ▸ (hcom s).mpr h)), j, hs⟩
  have hunit : ∀ s ∉ P, IsUnit (algebraMap B B' (algebraMap R B s)) := fun s hs =>
    IsLocalization.map_units B' (⟨algebraMap R B s, fun h => hs ((hcom s).mp h)⟩ : P'.primeCompl)
  have hloc : IsLocalization (Algebra.algebraMapSubmonoid B P.primeCompl) B' := by
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨_, s, hs, rfl⟩
      exact hunit s hs
    · intro z
      obtain ⟨⟨a, t⟩, ht⟩ := IsLocalization.surj P'.primeCompl z
      obtain ⟨s, hs, j, hsj⟩ := hden t t.2
      refine ⟨⟨(algebraMap R B e) ^ j * a, ⟨_, s, hs, rfl⟩⟩, ?_⟩
      simp only at ht ⊢
      rw [hsj, map_mul, map_mul, ← ht]; ring
    · intro x y hxy
      obtain ⟨⟨t, ht⟩, h⟩ := IsLocalization.exists_of_eq (M := P'.primeCompl) hxy
      obtain ⟨s, hs, j, hsj⟩ := hden t ht
      refine ⟨⟨_, s, hs, rfl⟩, ?_⟩
      simp only at h ⊢
      rw [hsj, mul_assoc, h, mul_assoc]
  have hlm : IsLocalizedModule P.primeCompl (IsScalarTower.toAlgHom R B B').toLinearMap :=
    isLocalizedModule_iff_isLocalization.mpr hloc
  let L := Localization.AtPrime P
  let f : L →+* B' := Localization.localRingHom P P' (algebraMap R B) hcomap
  have hfR : ∀ r : R, f (algebraMap R L r) = algebraMap B B' (algebraMap R B r) :=
    fun r => Localization.localRingHom_to_map _ _ _ _ r
  let _ : Algebra L B' := f.toAlgebra
  have hst : IsScalarTower R L B' := IsScalarTower.of_algebraMap_eq fun r => by
    change _ = f (algebraMap R L r)
    rw [hfR, IsScalarTower.algebraMap_apply R B B']
  have hsurj : Function.Surjective (algebraMap L B') := by
    intro z
    obtain ⟨⟨a, _, s, hs, rfl⟩, ht⟩ := IsLocalization.surj (Algebra.algebraMapSubmonoid B P.primeCompl) z
    obtain ⟨r, j, hr⟩ := K1 a
    have hse : e ^ j * s ∉ P := fun h =>
      (Ideal.IsPrime.mem_or_mem inferInstance h).elim (hej j) hs
    refine ⟨IsLocalization.mk' L r (⟨e ^ j * s, hse⟩ : P.primeCompl), ?_⟩
    apply (hunit _ hse).mul_right_cancel
    change f _ * _ = _
    rw [← hfR (e ^ j * s), ← map_mul,
      show IsLocalization.mk' L r (⟨e ^ j * s, hse⟩ : P.primeCompl) * algebraMap R L (e ^ j * s)
        = algebraMap R L r from IsLocalization.mk'_spec L r (⟨e ^ j * s, hse⟩ : P.primeCompl),
      hfR, hfR, hr, map_mul, map_mul, map_mul, map_pow]
    simp only at ht
    rw [← ht]; simp only [map_pow]; ring
  let E : LocalizedModule P.primeCompl B ≃ₗ[L] B' :=
    (IsLocalizedModule.iso P.primeCompl
      (IsScalarTower.toAlgHom R B B').toLinearMap).extendScalarsOfIsLocalization P.primeCompl L
  obtain ⟨rs', hm, hr, hd⟩ := hCM.2 P'
  obtain ⟨rs, rfl⟩ := (List.map_surjective_iff.mpr hsurj) rs'
  refine ⟨rs.length, ?_, ?_⟩
  · apply dep_equiv E.symm
    apply dep_of_reg
    · intro x hx
      have := hm _ (List.mem_map.mpr ⟨x, hx, rfl⟩)
      rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at this ⊢
      exact fun hu => this (hu.map (algebraMap L B'))
    · exact (isWeaklyRegular_map_algebraMap_iff B' B' rs).mp hr.toIsWeaklyRegular
  · rw [supportDim_eq_of_equiv E]
    let q := (Algebra.linearMap L B').quotKerEquivOfSurjective hsurj
    rw [← supportDim_eq_of_equiv q]
    change supportDim L (L ⧸ RingHom.ker (algebraMap L B')) ≤ _
    rw [supportDim_quotient_eq_ringKrullDim,
      ringKrullDim_eq_of_ringEquiv (RingHom.quotientKerEquivOfSurjective hsurj), hd, List.length_map]
    exact le_refl _

end baseabs

section subq
universe u
variable {R : Type u} [CommRing R] {X : Type u} [AddCommGroup X] [Module R X]
  {P : Ideal R} [P.IsPrime]

abbrev Q (A B : Submodule R X) : Type u := ↥B ⧸ A.submoduleOf B

theorem Q_mk_eq_zero {A B : Submodule R X} (x : B) :
    (Submodule.Quotient.mk x : Q A B) = 0 ↔ x.1 ∈ A := by
  rw [Submodule.Quotient.mk_eq_zero]; rfl

theorem Q_ses {n : ℕ} {A B C : Submodule R X} (hAB : A ≤ B) (hBC : B ≤ C)
    (h1 : CMn P n (Q A B)) (h2 : CMn P n (Q B C)) : CMn P n (Q A C) := by
  let f : Q A B →ₗ[R] Q A C := Submodule.mapQ (A.submoduleOf B) (A.submoduleOf C)
    (Submodule.inclusion hBC) (fun x hx => hx)
  let g : Q A C →ₗ[R] Q B C := Submodule.mapQ (A.submoduleOf C) (B.submoduleOf C)
    LinearMap.id (fun x hx => hAB hx)
  have hf : ∀ x : B, f (Submodule.Quotient.mk x) = Submodule.Quotient.mk (Submodule.inclusion hBC x) :=
    fun x => rfl
  have hg : ∀ x : C, g (Submodule.Quotient.mk x) = Submodule.Quotient.mk x := fun x => rfl
  refine CMn_ses f g ?_ ?_ ?_ h1 h2
  · rw [injective_iff_map_eq_zero]
    intro y hy
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    rw [hf, Q_mk_eq_zero] at hy
    rw [Q_mk_eq_zero]; exact hy
  · intro y
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    exact ⟨Submodule.Quotient.mk x, hg x⟩
  · intro y
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    rw [hg, Q_mk_eq_zero]
    constructor
    · intro h; exact ⟨Submodule.Quotient.mk ⟨x.1, h⟩, rfl⟩
    · rintro ⟨z, hz⟩
      obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ z
      rw [hf, ← sub_eq_zero, ← Submodule.Quotient.mk_sub, Q_mk_eq_zero] at hz
      have h3 : w.1 - x.1 ∈ B := hAB hz
      have := B.sub_mem w.2 h3
      simpa using this

/-- a map of subquotients, injective, with torsion cokernel -/
noncomputable def Qmap {A B A' B' : Submodule R X} (f : X →ₗ[R] X) (hA : ∀ x ∈ A, f x ∈ A')
    (hB : ∀ x ∈ B, f x ∈ B') : Q A B →ₗ[R] Q A' B' :=
  Submodule.mapQ (A.submoduleOf B) (A'.submoduleOf B') (f.restrict hB) (fun x hx => hA _ hx)

theorem Qmap_mk {A B A' B' : Submodule R X} (f : X →ₗ[R] X) (hA : ∀ x ∈ A, f x ∈ A')
    (hB : ∀ x ∈ B, f x ∈ B') (x : B) : Qmap f hA hB (Submodule.Quotient.mk x)
      = Submodule.Quotient.mk ⟨f x.1, hB _ x.2⟩ := rfl

theorem Qmap_inj {A B A' B' : Submodule R X} (f : X →ₗ[R] X) (hA : ∀ x ∈ A, f x ∈ A')
    (hB : ∀ x ∈ B, f x ∈ B') (h : ∀ x ∈ B, f x ∈ A' → x ∈ A) :
    Function.Injective (Qmap f hA hB) := by
  rw [injective_iff_map_eq_zero]
  intro y hy
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  rw [Qmap_mk, Q_mk_eq_zero] at hy
  rw [Q_mk_eq_zero]; exact h _ x.2 hy

theorem Q_iso {n : ℕ} {A B A' B' : Submodule R X} (f : X →ₗ[R] X) (hA : ∀ x ∈ A, f x ∈ A')
    (hB : ∀ x ∈ B, f x ∈ B') (h : ∀ x ∈ B, f x ∈ A' → x ∈ A)
    (hs : ∀ y ∈ B', ∃ x ∈ B, y - f x ∈ A') : CMn P n (Q A B) ↔ CMn P n (Q A' B') := by
  let e : Q A B ≃ₗ[R] Q A' B' := LinearEquiv.ofBijective (Qmap f hA hB) ⟨Qmap_inj f hA hB h, by
    intro y
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    obtain ⟨x, hx, hxy⟩ := hs y.1 y.2
    refine ⟨Submodule.Quotient.mk ⟨x, hx⟩, ?_⟩
    rw [Qmap_mk, eq_comm, ← sub_eq_zero, ← Submodule.Quotient.mk_sub, Q_mk_eq_zero]
    exact hxy⟩
  exact ⟨CMn_equiv e, CMn_equiv e.symm⟩

theorem Q_tors {n : ℕ} {A B B' : Submodule R X} (hBB : B ≤ B')
    (hs : ∀ y ∈ B', ∃ s ∈ P.primeCompl, s • y ∈ B) (h : CMn P n (Q A B')) :
    CMn P n (Q A B) := by
  refine CMn_congr (lmEquiv (Qmap (A := A) (B := B) (A' := A) (B' := B') LinearMap.id
    (fun x hx => hx) (fun x hx => hBB hx))
    (Qmap_inj _ _ _ (fun x _ hx => hx)) ?_).symm h
  intro y
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  obtain ⟨s, hs, hsy⟩ := hs y.1 y.2
  exact ⟨s, hs, Submodule.Quotient.mk ⟨_, hsy⟩, rfl⟩

end subq

section mon
universe u w
variable {k : Type u} [CommRing k] {G : Type w} [AddCommGroup G] {M : AddSubmonoid G}

noncomputable instance algX : Algebra (AddMonoidAlgebra k M) (AddMonoidAlgebra k G) :=
  (AddMonoidAlgebra.mapDomainRingHom k M.subtype).toAlgebra

theorem algX_single (m : M) (a : k) : algebraMap (AddMonoidAlgebra k M) (AddMonoidAlgebra k G)
    (AddMonoidAlgebra.single m a) = AddMonoidAlgebra.single (m : G) a := by
  change AddMonoidAlgebra.mapDomain _ _ = _
  rw [AddMonoidAlgebra.mapDomain_single]; rfl

theorem sm_coeff (m : M) (a : k) (x : AddMonoidAlgebra k G) (g : G) :
    ((AddMonoidAlgebra.single m a : AddMonoidAlgebra k M) • x).coeff g = a * x.coeff (-m + g) := by
  rw [Algebra.smul_def, algX_single, AddMonoidAlgebra.coeff_single_mul_apply]

variable (k M) in
/-- span of the monomials in the largest stable subset of D -/
noncomputable def K (D : Set G) : Submodule (AddMonoidAlgebra k M) (AddMonoidAlgebra k G) where
  carrier := {x | ∀ g, x.coeff g ≠ 0 → ∀ m ∈ M, m + g ∈ D}
  zero_mem' := by intro g hg; simp at hg
  add_mem' := by
    intro x y hx hy g hg
    by_cases h : x.coeff g = 0
    · refine hy g ?_
      intro h'; apply hg; simp [h, h']
    · exact hx g h
  smul_mem' := by
    intro r x hx
    induction r using AddMonoidAlgebra.induction_linear with
    | zero => intro g hg; simp at hg
    | add r s hr hs =>
      intro g hg
      rw [add_smul] at hg
      by_cases h : (r • x).coeff g = 0
      · refine hs g ?_
        intro h'; apply hg; simp [h, h']
      · exact hr g h
    | single m a =>
      intro g hg m' hm'
      rw [sm_coeff] at hg
      have := hx (-m + g) (right_ne_zero_of_mul hg) (m' + m) (M.add_mem hm' m.2)
      have e : m' + (m : G) + (-m + g) = m' + g := by abel
      rwa [e] at this

def Stab (M : AddSubmonoid G) (D : Set G) : Prop := ∀ m ∈ M, ∀ d ∈ D, m + d ∈ D

theorem mem_K {D : Set G} (hD : Stab M D) (x : AddMonoidAlgebra k G) :
    x ∈ K k M D ↔ ∀ g, x.coeff g ≠ 0 → g ∈ D := by
  constructor
  · intro h g hg
    simpa using h g hg 0 M.zero_mem
  · intro h g hg m hm
    exact hD m hm g (h g hg)

theorem K_mono {D E : Set G} (h : D ⊆ E) : K k M D ≤ K k M E :=
  fun _ hx g hg m hm => h (hx g hg m hm)

theorem K_split {D E F : Set G} (hD : Stab M D) (hE : Stab M E) (hF : Stab M F) (h : F ⊆ D ∪ E)
    {x : AddMonoidAlgebra k G} (hx : x ∈ K k M F) :
    ∃ y ∈ K k M D, ∃ z ∈ K k M E, x = y + z := by
  classical
  rw [mem_K hF] at hx
  refine ⟨.ofCoeff (x.coeff.filter (· ∈ D)), ?_, .ofCoeff (x.coeff.filter (¬ · ∈ D)), ?_, ?_⟩
  · rw [mem_K hD]
    intro g hg
    by_contra h'
    exact hg (Finsupp.filter_apply_neg _ _ h')
  · rw [mem_K hE]
    intro g hg
    by_cases h' : g ∈ D
    · exact absurd (Finsupp.filter_apply_neg (fun g => ¬ g ∈ D) _ (not_not.mpr h')) hg
    · have : x.coeff g ≠ 0 := by
        intro h0
        apply hg
        change (Finsupp.filter (fun g => ¬ g ∈ D) x.coeff) g = 0
        rw [Finsupp.filter_apply_pos (fun g => ¬ g ∈ D) _ h', h0]
      exact (h (hx g this)).resolve_left h'
  · rw [← AddMonoidAlgebra.ofCoeff_add, Finsupp.filter_pos_add_filter_neg]

variable (P : Ideal (AddMonoidAlgebra k M)) [P.IsPrime]

/-- torsion criterion -/
theorem tors {D E : Set G} (hD : Stab M D) (hE : Stab M E)
    (h : ∀ g ∈ D, ∃ f : M, (AddMonoidAlgebra.single f (1 : k)) ∉ P ∧ (f : G) + g ∈ E)
    {x : AddMonoidAlgebra k G} (hx : x ∈ K k M D) :
    ∃ s ∈ P.primeCompl, s • x ∈ K k M E := by
  classical
  rw [mem_K hD] at hx
  have key : ∀ t : Finset G, (∀ g ∈ t, g ∈ D) → ∃ f : M,
      (AddMonoidAlgebra.single f (1 : k)) ∉ P ∧ ∀ g ∈ t, (f : G) + g ∈ E := by
    intro t
    induction t using Finset.induction_on with
    | empty => intro _; exact ⟨0, fun h => (Ideal.IsPrime.ne_top (I := P) inferInstance)
        ((Ideal.eq_top_iff_one _).mpr h), by simp⟩
    | insert a t ha ih =>
      intro ht
      obtain ⟨f, hf, hf'⟩ := ih fun g hg => ht g (Finset.mem_insert_of_mem hg)
      obtain ⟨f2, h2, h2'⟩ := h a (ht a (Finset.mem_insert_self _ _))
      refine ⟨f + f2, ?_, ?_⟩
      · intro hh
        have : (AddMonoidAlgebra.single (f + f2) (1 : k))
          = AddMonoidAlgebra.single f (1 : k) * AddMonoidAlgebra.single f2 (1 : k) := by
            rw [AddMonoidAlgebra.single_mul_single, one_mul]
        rw [this] at hh
        exact (Ideal.IsPrime.mem_or_mem inferInstance hh).elim hf h2
      · intro g hg
        rcases Finset.mem_insert.mp hg with rfl | hg
        · have := hE f f.2 _ h2'
          simpa [add_assoc] using this
        · have := hE f2 f2.2 _ (hf' g hg)
          rw [AddSubmonoid.coe_add]
          convert this using 1; abel
  obtain ⟨f, hf, hf'⟩ := key x.coeff.support (fun g hg => hx g (Finsupp.mem_support_iff.mp hg))
  refine ⟨_, hf, ?_⟩
  rw [mem_K hE]
  intro g hg
  rw [sm_coeff, one_mul] at hg
  have := hf' _ (Finsupp.mem_support_iff.mpr hg)
  simpa using this

def Good (n : ℕ) (C : Set G) : Prop :=
  ∀ D D' : Set G, Stab M D → Stab M D' → D' ⊆ D → D \ D' = C → CMn P n (Q (K k M D') (K k M D))

variable {P}

def hull (M : AddSubmonoid G) (C : Set G) : Set G := {g | ∃ m ∈ M, ∃ c ∈ C, g = m + c}

theorem hull_stab (C : Set G) : Stab M (hull M C) := by
  rintro m hm _ ⟨m', hm', c, hc, rfl⟩
  exact ⟨m + m', M.add_mem hm hm', c, hc, by abel⟩

theorem inter_stab {D E : Set G} (h : Stab M D) (h' : Stab M E) : Stab M (D ∩ E) :=
  fun m hm d hd => ⟨h m hm d hd.1, h' m hm d hd.2⟩

theorem union_stab {D E : Set G} (h : Stab M D) (h' : Stab M E) : Stab M (D ∪ E) :=
  fun m hm d hd => hd.elim (fun hd => Or.inl (h m hm d hd)) (fun hd => Or.inr (h' m hm d hd))

theorem to_hull {n : ℕ} {D D' C : Set G} (hD : Stab M D) (hD' : Stab M D') (hs : D' ⊆ D)
    (hC : D \ D' = C) : CMn P n (Q (K k M (hull M C ∩ D')) (K k M (hull M C))) ↔
      CMn P n (Q (K k M D') (K k M D)) := by
  have hCD : hull M C ⊆ D := by
    rintro _ ⟨m, hm, c, hc, rfl⟩
    rw [← hC] at hc
    exact hD m hm c hc.1
  refine Q_iso LinearMap.id (fun x hx => K_mono Set.inter_subset_right hx)
    (fun x hx => K_mono hCD hx) ?_ ?_
  · intro x hx hx'
    rw [LinearMap.id_apply, mem_K hD'] at hx'
    rw [mem_K (hull_stab C)] at hx
    rw [mem_K (inter_stab (hull_stab C) hD')]
    exact fun g hg => ⟨hx g hg, hx' g hg⟩
  · intro y hy
    obtain ⟨a, ha, b, hb, rfl⟩ := K_split (hull_stab C) hD' hD (by
      intro g hg
      by_cases h : g ∈ D'
      · exact Or.inr h
      · exact Or.inl ⟨0, M.zero_mem, g, hC ▸ ⟨hg, h⟩, by simp⟩) hy
    exact ⟨a, ha, by simpa using hb⟩

theorem good_of_one {n : ℕ} {D D' : Set G} (hD : Stab M D) (hD' : Stab M D') (hs : D' ⊆ D)
    (h : CMn P n (Q (K k M D') (K k M D))) : Good P n (D \ D') := by
  intro E E' hE hE' hsE hC
  rw [← to_hull hE hE' hsE hC]
  rw [← to_hull hD hD' hs rfl] at h
  have : hull M (D \ D') ∩ D' = hull M (D \ D') ∩ E' := by
    ext g
    simp only [Set.mem_inter_iff]
    refine and_congr_right ?_
    rintro ⟨m, hm, c, hc, rfl⟩
    have h1 : m + c ∈ D := hD m hm c hc.1
    have h2 : m + c ∈ E := by rw [← hC] at hc; exact hE m hm c hc.1
    have h3 : m + c ∈ E \ E' ↔ m + c ∈ D \ D' := by rw [hC]
    constructor
    · intro h4; by_contra h5; exact (h3.mp ⟨h2, h5⟩).2 h4
    · intro h4; by_contra h5; exact (h3.mpr ⟨h1, h5⟩).2 h4
  rwa [this] at h

theorem good_split {n : ℕ} {D E D' : Set G} (hD : Stab M D) (hE : Stab M E) (hD' : Stab M D')
    (h1 : D' ⊆ E) (h2 : E ⊆ D) (g1 : Good P n (D \ E)) (g2 : Good P n (E \ D')) :
    Good P n (D \ D') :=
  good_of_one hD hD' (h1.trans h2) (Q_ses (K_mono h1) (K_mono h2) (g2 E D' hE hD' h1 rfl)
    (g1 D E hD hE h2 rfl))

theorem good_zero {n : ℕ} {C : Set G}
    (h : ∀ c ∈ C, ∃ f : M, (AddMonoidAlgebra.single f (1 : k)) ∉ P ∧ (f : G) + c ∉ C) :
    Good P n C := by
  intro D D' hD hD' hs hC
  apply CMn_zero
  intro y
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  obtain ⟨s, hs, hsx⟩ := tors P hD hD' (by
    intro g hg
    by_cases h' : g ∈ D'
    · exact ⟨0, fun h => (Ideal.IsPrime.ne_top (I := P) inferInstance)
        ((Ideal.eq_top_iff_one _).mpr h), by simpa using h'⟩
    · obtain ⟨f, hf, hf'⟩ := h g (hC ▸ ⟨hg, h'⟩)
      refine ⟨f, hf, ?_⟩
      by_contra h5
      exact hf' (hC ▸ ⟨hD f f.2 g hg, h5⟩)) x.2
  exact ⟨s, hs, (Q_mk_eq_zero (s • x)).mpr hsx⟩

theorem trans_stab {D : Set G} (hD : Stab M D) (g : G) : Stab M {d | d + g ∈ D} := by
  intro m hm d hd
  have := hD m hm _ hd
  simpa [add_assoc] using this

/-- multiplication by a monomial of the group -/
noncomputable def shift (g : G) : AddMonoidAlgebra k G →ₗ[AddMonoidAlgebra k M] AddMonoidAlgebra k G where
  toFun x := AddMonoidAlgebra.single g 1 * x
  map_add' x y := mul_add _ _ _
  map_smul' r x := by simp only [Algebra.smul_def, RingHom.id_apply]; ring

theorem shift_coeff (g : G) (x : AddMonoidAlgebra k G) (h : G) :
    (shift (k := k) (M := M) g x).coeff h = x.coeff (-g + h) := by
  change (AddMonoidAlgebra.single g (1 : k) * x).coeff h = _
  rw [AddMonoidAlgebra.coeff_single_mul_apply, one_mul]

theorem shift_shift (g : G) (x : AddMonoidAlgebra k G) :
    shift (k := k) (M := M) g (shift (k := k) (M := M) (-g) x) = x := by
  ext h
  rw [shift_coeff, shift_coeff]; congr 1; abel

theorem good_trans {n : ℕ} {C C' : Set G} (g : G) (h : Good P n C)
    (hC : ∀ m, m ∈ C' ↔ m - g ∈ C) : Good P n C' := by
  intro D D' hD hD' hs hDC
  have h1 := h {d | d + g ∈ D} {d | d + g ∈ D'} (trans_stab hD g) (trans_stab hD' g)
    (fun d hd => hs hd) (by
      ext d
      have := hC (d + g)
      rw [← hDC] at this
      simpa using this)
  refine (Q_iso (shift g) ?_ ?_ ?_ ?_).mp h1
  · intro x hx
    rw [mem_K (trans_stab hD' g)] at hx
    rw [mem_K hD']
    intro a ha
    rw [shift_coeff] at ha
    have : -g + a + g ∈ D' := hx _ ha
    rwa [show -g + a + g = a by abel] at this
  · intro x hx
    rw [mem_K (trans_stab hD g)] at hx
    rw [mem_K hD]
    intro a ha
    rw [shift_coeff] at ha
    have : -g + a + g ∈ D := hx _ ha
    rwa [show -g + a + g = a by abel] at this
  · intro x _ hx
    rw [mem_K hD'] at hx
    rw [mem_K (trans_stab hD' g)]
    intro a ha
    exact hx (a + g) (by rw [shift_coeff]; rwa [show -g + (a + g) = a by abel])
  · intro y hy
    refine ⟨shift (k := k) (M := M) (-g) y, ?_, ?_⟩
    · rw [mem_K hD] at hy
      rw [mem_K (trans_stab hD g)]
      intro a ha
      rw [shift_coeff] at ha
      have := hy _ ha
      rwa [neg_neg, add_comm] at this
    · rw [shift_shift, sub_self]; exact zero_mem _

theorem M_stab : Stab M (M : Set G) := fun _ hm _ hd => M.add_mem hm hd

theorem K_M_le : K k M (M : Set G) ≤ LinearMap.range
    (Algebra.linearMap (AddMonoidAlgebra k M) (AddMonoidAlgebra k G)) := by
  intro x hx
  rw [mem_K M_stab] at hx
  have : x = ∑ g ∈ x.coeff.support, AddMonoidAlgebra.single g (x.coeff g) := by
    ext a
    rw [AddMonoidAlgebra.coeff_sum]
    simp only [AddMonoidAlgebra.coeff_single]
    exact DFunLike.congr_fun (Finsupp.sum_single x.coeff).symm a
  rw [this]
  refine Submodule.sum_mem _ fun g hg => ?_
  exact ⟨AddMonoidAlgebra.single ⟨g, hx g (Finsupp.mem_support_iff.mp hg)⟩ (x.coeff g),
    algX_single _ _⟩

theorem finite_K [IsNoetherianRing (AddMonoidAlgebra k M)] {D : Set G} (hD : Stab M D) (w : G)
    (hw : ∀ d ∈ D, w + d ∈ M) : IsNoetherian (AddMonoidAlgebra k M) (K k M D) := by
  have h1 : IsNoetherian (AddMonoidAlgebra k M) (K k M (M : Set G)) :=
    isNoetherian_of_le K_M_le
  let f : K k M D →ₗ[AddMonoidAlgebra k M] K k M (M : Set G) :=
    (shift w).restrict (fun x hx => by
      rw [mem_K hD] at hx
      rw [mem_K M_stab]
      intro a ha
      rw [shift_coeff] at ha
      have := hw _ (hx _ ha)
      simpa using this)
  refine isNoetherian_of_injective f ?_
  intro x y hxy
  have h2 : shift (k := k) (M := M) w x.1 = shift (k := k) (M := M) w y.1 := congrArg Subtype.val hxy
  have h3 := congrArg (shift (k := k) (M := M) (-w)) h2
  have h4 : ∀ z, shift (k := k) (M := M) (-w) (shift (k := k) (M := M) w z) = z := by
    intro z
    have := shift_shift (k := k) (M := M) (-w) z
    rwa [neg_neg] at this
  rw [h4, h4] at h3
  exact Subtype.ext h3

theorem single_smul (v : M) (x : AddMonoidAlgebra k G) :
    (AddMonoidAlgebra.single v (1 : k) : AddMonoidAlgebra k M) • x
      = shift (k := k) (M := M) (v : G) x := by
  rw [Algebra.smul_def, algX_single]; rfl

theorem good_smul_core [IsNoetherianRing (AddMonoidAlgebra k M)] {n : ℕ} {E E' : Set G}
    (hE : Stab M E) (hE' : Stab M E') (hs : E' ⊆ E)
    (hfin : IsNoetherian (AddMonoidAlgebra k M) (K k M E))
    (v : M) (hv : AddMonoidAlgebra.single v (1 : k) ∈ P)
    (hvC : ∀ c ∈ E \ E', (v : G) + c ∈ E \ E')
    (h : Good P n ((E \ E') \ {m | m - v ∈ E \ E'})) : Good P (n + 1) (E \ E') := by
  refine good_of_one hE hE' hs ?_
  have hT := trans_stab hE (-(v : G))
  have hE2 := union_stab hE' hT
  have hs2 : E' ∪ {d | d + -(v : G) ∈ E} ⊆ E := by
    rintro d (hd | hd)
    · exact hs hd
    · have := hE v v.2 _ hd
      simpa using this
  have hd : E \ (E' ∪ {d | d + -(v : G) ∈ E}) = (E \ E') \ {m | m - v ∈ E \ E'} := by
    ext m
    simp only [Set.mem_diff, Set.mem_union, Set.mem_setOf_eq, not_or, ← sub_eq_add_neg]
    constructor
    · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h1, h2⟩, fun h4 => h3 h4.1⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩
      refine ⟨h1, h2, fun h4 => h3 ⟨h4, fun h5 => h2 ?_⟩⟩
      have := hE' v v.2 _ h5
      simpa using this
  have h' := h _ _ hE hE2 hs2 hd
  have : Module.Finite (AddMonoidAlgebra k M) (Q (K k M E') (K k M E)) := inferInstance
  let g : Q (K k M E') (K k M E) →ₗ[AddMonoidAlgebra k M]
      Q (K k M (E' ∪ {d | d + -(v : G) ∈ E})) (K k M E) :=
    Qmap LinearMap.id (fun x hx => K_mono Set.subset_union_left hx) (fun x hx => hx)
  refine CMn_smul hv ?_ g ?_ ?_ h'
  · intro y hy
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    rw [← Submodule.Quotient.mk_smul, Q_mk_eq_zero] at hy
    rw [Q_mk_eq_zero, mem_K hE']
    rw [Submodule.coe_smul, single_smul, mem_K hE'] at hy
    intro a ha
    have h1 : a ∈ E := (mem_K hE _).mp x.2 a ha
    by_contra h2
    refine (hvC a ⟨h1, h2⟩).2 (hy _ ?_)
    rw [shift_coeff]; simpa using ha
  · intro y
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    exact ⟨Submodule.Quotient.mk x, rfl⟩
  · intro y
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    have hgx : g (Submodule.Quotient.mk x) = Submodule.Quotient.mk x := rfl
    rw [hgx, Q_mk_eq_zero]
    constructor
    · intro hx
      obtain ⟨a, ha, b, hb, hab⟩ := K_split hE' hT hE2 le_rfl hx
      have hb' : shift (k := k) (M := M) (-(v : G)) b ∈ K k M E := by
        rw [mem_K hT] at hb
        rw [mem_K hE]
        intro c hc
        rw [shift_coeff] at hc
        have := hb _ hc
        simp only [Set.mem_setOf_eq] at this
        rwa [show - -(v : G) + c + -(v : G) = c by abel] at this
      refine ⟨Submodule.Quotient.mk ⟨_, hb'⟩, ?_⟩
      rw [← Submodule.Quotient.mk_smul, ← sub_eq_zero, ← Submodule.Quotient.mk_sub, Q_mk_eq_zero,
        Submodule.coe_sub, Submodule.coe_smul, single_smul, shift_shift, hab]
      have := (K k M E').neg_mem ha
      simpa using this
    · rintro ⟨z, hz⟩
      obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ z
      rw [← Submodule.Quotient.mk_smul, ← sub_eq_zero, ← Submodule.Quotient.mk_sub, Q_mk_eq_zero,
        Submodule.coe_sub, Submodule.coe_smul, single_smul] at hz
      have h1 : shift (k := k) (M := M) (v : G) b.1 ∈ K k M (E' ∪ {d | d + -(v : G) ∈ E}) := by
        rw [mem_K hE2]
        intro c hc
        rw [shift_coeff] at hc
        right
        have := (mem_K hE _).mp b.2 _ hc
        rwa [add_comm] at this
      have := Submodule.sub_mem _ h1 (K_mono Set.subset_union_left hz)
      simpa using this

theorem good_smul [IsNoetherianRing (AddMonoidAlgebra k M)] {n : ℕ} {D D' : Set G}
    (hD : Stab M D) (hD' : Stab M D')
    (v : M) (hv : AddMonoidAlgebra.single v (1 : k) ∈ P)
    (hvC : ∀ c ∈ D \ D', (v : G) + c ∈ D \ D') (w : G) (hw : ∀ c ∈ D \ D', w + c ∈ M)
    (h : Good P n ((D \ D') \ {m | m - v ∈ D \ D'})) : Good P (n + 1) (D \ D') := by
  have hE := hull_stab (M := M) (D \ D')
  have hE' := inter_stab hE hD'
  have hCE : hull M (D \ D') \ (hull M (D \ D') ∩ D') = D \ D' := by
    ext g
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨?_, fun h3 => h2 ⟨h1, h3⟩⟩
      obtain ⟨m, hm, c, hc, rfl⟩ := h1
      exact hD m hm c hc.1
    · intro hg; exact ⟨⟨0, M.zero_mem, g, hg, by simp⟩, fun h3 => hg.2 h3.2⟩
  have hfin : IsNoetherian (AddMonoidAlgebra k M) (K k M (hull M (D \ D'))) := finite_K hE w (by
    rintro _ ⟨m, hm, c, hc, rfl⟩
    have := M.add_mem hm (hw c hc)
    rwa [show m + (w + c) = w + (m + c) by abel] at this)
  have key := good_smul_core (n := n) hE hE' Set.inter_subset_left hfin v hv
  rw [hCE] at key
  exact key hvC h

end mon
section grp
universe u w
variable {k : Type u} [CommRing k] {G : Type w} [AddCommGroup G] {M : AddSubmonoid G}
  {P : Ideal (AddMonoidAlgebra k M)} [P.IsPrime]

theorem one_notMem : (AddMonoidAlgebra.single (0 : M) (1 : k)) ∉ P := fun h =>
  (Ideal.IsPrime.ne_top (I := P) inferInstance) ((Ideal.eq_top_iff_one _).mpr h)

theorem single_add_mem_iff (m m' : M) : AddMonoidAlgebra.single (m + m') (1 : k) ∈ P ↔
    AddMonoidAlgebra.single m (1 : k) ∈ P ∨ AddMonoidAlgebra.single m' (1 : k) ∈ P := by
  rw [show AddMonoidAlgebra.single (m + m') (1 : k)
    = AddMonoidAlgebra.single m 1 * AddMonoidAlgebra.single m' 1 by
      rw [AddMonoidAlgebra.single_mul_single, one_mul]]
  exact Ideal.IsPrime.mul_mem_iff_mem_or_mem inferInstance

theorem single_nsmul_notMem {m : M} (h : AddMonoidAlgebra.single m (1 : k) ∉ P) (j : ℕ) :
    AddMonoidAlgebra.single (j • m) (1 : k) ∉ P := by
  induction j with
  | zero => rw [zero_smul]; exact one_notMem
  | succ j ih => rw [succ_nsmul, single_add_mem_iff]; tauto

theorem Z_stab {H : AddSubgroup G} (hface : ∀ m ∈ M, ∀ m' ∈ M, m + m' ∈ H → m ∈ H) :
    Stab M (hull M (H : Set G) \ H) := by
  rintro m hm d ⟨hd, hdH⟩
  refine ⟨hull_stab _ m hm d hd, fun h => hdH ?_⟩
  obtain ⟨m', hm', h', hh', rfl⟩ := hd
  have h1 : m + m' ∈ H := by
    have := H.sub_mem h hh'
    rwa [show m + (m' + h') - h' = m + m' by abel] at this
  exact H.add_mem (hface m' hm' m hm (by rwa [add_comm])) hh'

open Classical in
/-- projection of the monoid ring to the group ring of a face -/
noncomputable def rho (H : AddSubgroup G) (hface : ∀ m ∈ M, ∀ m' ∈ M, m + m' ∈ H → m ∈ H) :
    AddMonoidAlgebra k M →ₐ[k] AddMonoidAlgebra k H :=
  AddMonoidAlgebra.lift k (AddMonoidAlgebra k H) M
    { toFun := fun m => if h : ((Multiplicative.toAdd m : M) : G) ∈ H then
        AddMonoidAlgebra.single (⟨_, h⟩ : H) 1 else 0
      map_one' := by
        rw [dif_pos (show ((Multiplicative.toAdd (1 : Multiplicative M) : M) : G) ∈ H from H.zero_mem)]
        rfl
      map_mul' := by
        intro x y
        have hx : ((Multiplicative.toAdd (x * y) : M) : G)
          = ((Multiplicative.toAdd x : M) : G) + ((Multiplicative.toAdd y : M) : G) := rfl
        by_cases h1 : ((Multiplicative.toAdd x : M) : G) ∈ H
        · by_cases h2 : ((Multiplicative.toAdd y : M) : G) ∈ H
          · rw [dif_pos h1, dif_pos h2, dif_pos (by rw [hx]; exact H.add_mem h1 h2),
              AddMonoidAlgebra.single_mul_single, one_mul]
            rfl
          · rw [dif_neg h2, mul_zero, dif_neg]
            rw [hx]; intro h; exact h2 (hface _ (Multiplicative.toAdd y).2 _
              (Multiplicative.toAdd x).2 (by rwa [add_comm]))
        · rw [dif_neg h1, zero_mul, dif_neg]
          rw [hx]; intro h; exact h1 (hface _ (Multiplicative.toAdd x).2 _
              (Multiplicative.toAdd y).2 h) }

theorem rho_pos (H : AddSubgroup G) (hface : ∀ m ∈ M, ∀ m' ∈ M, m + m' ∈ H → m ∈ H) (m : M) (a : k)
    (h : (m : G) ∈ H) : rho H hface (AddMonoidAlgebra.single m a)
      = AddMonoidAlgebra.single (⟨m, h⟩ : H) a := by
  classical
  rw [rho, AddMonoidAlgebra.lift_single]
  change a • (if h : (m : G) ∈ H then AddMonoidAlgebra.single (⟨_, h⟩ : H) (1 : k) else 0) = _
  rw [dif_pos h, AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one]

theorem rho_neg (H : AddSubgroup G) (hface : ∀ m ∈ M, ∀ m' ∈ M, m + m' ∈ H → m ∈ H) (m : M) (a : k)
    (h : (m : G) ∉ H) : rho H hface (AddMonoidAlgebra.single m a) = 0 := by
  classical
  rw [rho, AddMonoidAlgebra.lift_single]
  change a • (if h : (m : G) ∈ H then AddMonoidAlgebra.single (⟨_, h⟩ : H) (1 : k) else 0) = _
  rw [dif_neg h, smul_zero]

theorem rho_coeff (H : AddSubgroup G) (hface : ∀ m ∈ M, ∀ m' ∈ M, m + m' ∈ H → m ∈ H)
    (r : AddMonoidAlgebra k M) (m : M) (h : (m : G) ∈ H) :
    (rho H hface r).coeff ⟨m, h⟩ = r.coeff m := by
  classical
  induction r using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add r s hr hs => rw [map_add, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_add,
      Finsupp.add_apply, Finsupp.add_apply, hr, hs]
  | single m' a =>
    by_cases h' : (m' : G) ∈ H
    · rw [rho_pos H hface m' a h', AddMonoidAlgebra.coeff_single, AddMonoidAlgebra.coeff_single,
        Finsupp.single_apply, Finsupp.single_apply]
      simp only [Subtype.ext_iff]
    · rw [rho_neg H hface m' a h', AddMonoidAlgebra.coeff_single, Finsupp.single_apply, if_neg]
      · simp
      · rintro rfl; exact h' h

noncomputable def iot (H : AddSubgroup G) : AddMonoidAlgebra k H →+* AddMonoidAlgebra k G :=
  AddMonoidAlgebra.mapDomainRingHom k H.subtype

theorem iot_single (H : AddSubgroup G) (h : H) (a : k) :
    iot H (AddMonoidAlgebra.single h a) = AddMonoidAlgebra.single (h : G) a := by
  change AddMonoidAlgebra.mapDomain _ _ = _
  rw [AddMonoidAlgebra.mapDomain_single]; rfl

theorem iot_coeff (H : AddSubgroup G) (y : AddMonoidAlgebra k H) (h : H) :
    (iot H y).coeff h = y.coeff h :=
  Finsupp.mapDomain_apply (f := H.subtype) H.subtype_injective y.coeff h

theorem iot_coeff_notMem (H : AddSubgroup G) (y : AddMonoidAlgebra k H) (g : G) (hg : g ∉ H) :
    (iot H y).coeff g = 0 :=
  Finsupp.mapDomain_notin_range (f := H.subtype) y.coeff g (by
    rintro ⟨h, rfl⟩; exact hg h.2)

theorem good_base [IsNoetherianRing (AddMonoidAlgebra k M)] {H : AddSubgroup G}
    (hface : ∀ m ∈ M, ∀ m' ∈ M, m + m' ∈ H → m ∈ H) (v : M) (hvH : (v : G) ∈ H)
    (hinf : ∀ h ∈ H, ∃ j : ℕ, j • (v : G) + h ∈ M)
    (hv : AddMonoidAlgebra.single v (1 : k) ∉ P)
    (hF : ∀ m : M, AddMonoidAlgebra.single m (1 : k) ∉ P → (m : G) ∈ H)
    (hCM : IsCohenMacaulay (AddMonoidAlgebra k H)) : ∃ b, Good P b (H : Set G) := by
  classical
  let _ : Algebra (AddMonoidAlgebra k M) (AddMonoidAlgebra k H) := (rho H hface).toRingHom.toAlgebra
  have hal : ∀ r, algebraMap (AddMonoidAlgebra k M) (AddMonoidAlgebra k H) r = rho H hface r :=
    fun r => rfl
  have hev : algebraMap (AddMonoidAlgebra k M) (AddMonoidAlgebra k H) (AddMonoidAlgebra.single v 1)
      = AddMonoidAlgebra.single (⟨v, hvH⟩ : H) 1 := by rw [hal, rho_pos]
  obtain ⟨b, hb⟩ := base_abs (B := AddMonoidAlgebra k H) P (AddMonoidAlgebra.single v 1) hv (by
      rw [hev]
      refine IsUnit.of_mul_eq_one (AddMonoidAlgebra.single (-⟨v, hvH⟩ : H) 1) ?_
      rw [AddMonoidAlgebra.single_mul_single, add_neg_cancel, one_mul]; rfl)
    (by
      intro y
      rw [hev]
      induction y using AddMonoidAlgebra.induction_linear with
      | zero => exact ⟨0, 0, by simp⟩
      | add y z hy hz =>
        obtain ⟨r, j, hr⟩ := hy
        obtain ⟨r', j', hr'⟩ := hz
        refine ⟨(AddMonoidAlgebra.single v 1) ^ j' * r + (AddMonoidAlgebra.single v 1) ^ j * r',
          j + j', ?_⟩
        rw [map_add, map_mul, map_mul, map_pow, map_pow, hev, hr, hr']; ring
      | single h a =>
        obtain ⟨j, hj⟩ := hinf h h.2
        have hjH : j • (v : G) + h ∈ H := H.add_mem (H.nsmul_mem hvH _) h.2
        refine ⟨AddMonoidAlgebra.single ⟨_, hj⟩ a, j, ?_⟩
        rw [hal, rho_pos H hface _ _ hjH, AddMonoidAlgebra.single_pow, one_pow,
          AddMonoidAlgebra.single_mul_single, one_mul]
        rfl)
    (by
      intro r hr
      rw [hal] at hr
      have h1 : r = ∑ m ∈ r.coeff.support, AddMonoidAlgebra.single m (r.coeff m) := by
        ext a
        rw [AddMonoidAlgebra.coeff_sum]
        simp only [AddMonoidAlgebra.coeff_single]
        exact DFunLike.congr_fun (Finsupp.sum_single r.coeff).symm a
      rw [h1]
      refine P.sum_mem fun m hm => ?_
      have h2 : (m : G) ∉ H := by
        intro h
        have := rho_coeff H hface r m h
        rw [hr] at this
        exact (Finsupp.mem_support_iff.mp hm) this.symm
      have h3 : AddMonoidAlgebra.single m (1 : k) ∈ P := by
        by_contra h; exact h2 (hF m h)
      have : AddMonoidAlgebra.single m (r.coeff m)
          = AddMonoidAlgebra.single 0 (r.coeff m) * AddMonoidAlgebra.single m 1 := by
        rw [AddMonoidAlgebra.single_mul_single, zero_add, mul_one]
      rw [this]; exact P.mul_mem_left _ h3) hCM
  refine ⟨b, ?_⟩
  have hD := hull_stab (M := M) (H : Set G)
  have hZ := Z_stab hface
  have hHD : (H : Set G) ⊆ hull M (H : Set G) := fun h hh => ⟨0, M.zero_mem, h, hh, by simp⟩
  have hdd : hull M (H : Set G) \ (hull M (H : Set G) \ H) = H := by
    rw [Set.diff_diff_right_self, Set.inter_eq_right.mpr hHD]
  rw [← hdd]
  refine good_of_one hD hZ Set.diff_subset ?_
  have hi : ∀ y : AddMonoidAlgebra k H, iot H y ∈ K k M (hull M (H : Set G)) := by
    intro y
    rw [mem_K hD]
    intro g hg
    by_contra h
    exact hg (iot_coeff_notMem H y g (fun h' => h (hHD h')))
  have hsm : ∀ (r : AddMonoidAlgebra k M) (y : AddMonoidAlgebra k H),
      iot H (rho H hface r * y) - r • iot H y ∈ K k M (hull M (H : Set G) \ H) := by
    intro r y
    induction r using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add r s hr hs =>
      have := Submodule.add_mem _ hr hs
      rw [map_add, add_mul, map_add, add_smul]
      convert this using 1; abel
    | single m a =>
      induction y using AddMonoidAlgebra.induction_linear with
      | zero => simp
      | add y z hy hz =>
        have := Submodule.add_mem _ hy hz
        rw [mul_add, map_add, map_add, smul_add]
        convert this using 1; abel
      | single h c =>
        rw [iot_single, Algebra.smul_def (AddMonoidAlgebra.single m a), algX_single,
          AddMonoidAlgebra.single_mul_single]
        by_cases hm : (m : G) ∈ H
        · rw [rho_pos H hface m a hm, AddMonoidAlgebra.single_mul_single, iot_single]
          simp
        · rw [rho_neg H hface m a hm, zero_mul, map_zero, zero_sub]
          refine Submodule.neg_mem _ ?_
          rw [mem_K hZ]
          intro g hg
          have : g = m + h := by
            by_contra hne
            exact hg (by rw [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne hne])
          subst this
          refine ⟨⟨m, m.2, h, h.2, rfl⟩, fun h' => hm ?_⟩
          have := H.sub_mem h' h.2
          simpa using this
  let θ : AddMonoidAlgebra k H →ₗ[AddMonoidAlgebra k M]
      Q (K k M (hull M (H : Set G) \ H)) (K k M (hull M (H : Set G))) :=
    { toFun := fun y => Submodule.Quotient.mk ⟨iot H y, hi y⟩
      map_add' := fun x y => by
        rw [← Submodule.Quotient.mk_add]; congr 1; ext1; exact map_add _ _ _
      map_smul' := fun r y => by
        rw [RingHom.id_apply, ← Submodule.Quotient.mk_smul, ← sub_eq_zero,
          ← Submodule.Quotient.mk_sub, Q_mk_eq_zero]
        exact hsm r y }
  refine CMn_equiv (LinearEquiv.ofBijective θ ⟨?_, ?_⟩) hb
  · rw [injective_iff_map_eq_zero]
    intro y hy
    have h1 : iot H y ∈ K k M (hull M (H : Set G) \ H) := (Q_mk_eq_zero _).mp hy
    rw [mem_K hZ] at h1
    ext h
    by_contra h2
    exact (h1 h (by rw [iot_coeff]; exact h2)).2 h.2
  · intro z
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ z
    refine ⟨.ofCoeff (x.1.coeff.comapDomain H.subtype H.subtype_injective.injOn), ?_⟩
    change Submodule.Quotient.mk _ = _
    rw [← sub_eq_zero, ← Submodule.Quotient.mk_sub, Q_mk_eq_zero, mem_K hZ]
    intro g hg
    have hg' : (iot H (.ofCoeff (x.1.coeff.comapDomain H.subtype H.subtype_injective.injOn))).coeff g
      - x.1.coeff g ≠ 0 := hg
    by_cases hgH : g ∈ H
    · exfalso
      apply hg'
      rw [iot_coeff H _ ⟨g, hgH⟩]
      exact sub_self _
    · rw [iot_coeff_notMem H _ g hgH, zero_sub, neg_ne_zero] at hg'
      exact ⟨(mem_K hD _).mp x.2 g hg', hgH⟩

theorem Cset_add {H : AddSubgroup G} {u : G} {N : ℕ} {m c : G} (hm : m ∈ M) (hmH : m ∈ H)
    (hc : c ∈ Cset M H u N) : m + c ∈ Cset M H u N := by
  refine ⟨H.add_mem hmH hc.1, ?_⟩
  have := M.add_mem (M.nsmul_mem hm N) hc.2
  rwa [show N • m + (N • c - u) = N • (m + c) - u by rw [smul_add]; abel] at this

theorem ZC_stab {H : AddSubgroup G} (hface : ∀ m ∈ M, ∀ m' ∈ M, m + m' ∈ H → m ∈ H) (u : G) (N : ℕ) :
    Stab M ((hull M (H : Set G) \ H) ∪ Cset M H u N) := by
  rintro m hm d (hd | hd)
  · exact Or.inl (Z_stab hface m hm d hd)
  · by_cases h : m ∈ H
    · exact Or.inr (Cset_add hm h hd)
    · refine Or.inl ⟨⟨m, hm, d, hd.1, rfl⟩, fun h' => h ?_⟩
      have := H.sub_mem h' hd.1
      simpa using this

theorem good_base_shift {H : AddSubgroup G}
    (hface : ∀ m ∈ M, ∀ m' ∈ M, m + m' ∈ H → m ∈ H) (v : M) (hvH : (v : G) ∈ H)
    (hinf : ∀ h ∈ H, ∃ j : ℕ, j • (v : G) + h ∈ M)
    (hv : AddMonoidAlgebra.single v (1 : k) ∉ P) {b : ℕ} (hb : Good P b (H : Set G))
    {u : G} (hu : u ∈ H) {N : ℕ} (hN : 0 < N) : Good P b (Cset M H u N) := by
  have hD := hull_stab (M := M) (H : Set G)
  have hZ := Z_stab hface
  have hHD : (H : Set G) ⊆ hull M (H : Set G) := fun h hh => ⟨0, M.zero_mem, h, hh, by simp⟩
  have hdd : hull M (H : Set G) \ (hull M (H : Set G) \ H) = H := by
    rw [Set.diff_diff_right_self, Set.inter_eq_right.mpr hHD]
  have hE := ZC_stab hface u N
  have hED : ((hull M (H : Set G) \ H) ∪ Cset M H u N) ⊆ hull M (H : Set G) := by
    rintro d (hd | hd)
    · exact hd.1
    · exact hHD hd.1
  have hC : ((hull M (H : Set G) \ H) ∪ Cset M H u N) \ (hull M (H : Set G) \ H) = Cset M H u N := by
    ext d
    constructor
    · rintro ⟨h1 | h1, h2⟩
      · exact absurd h1 h2
      · exact h1
    · intro h1; exact ⟨Or.inr h1, fun h2 => h2.2 h1.1⟩
  rw [← hC]
  refine good_of_one hE hZ Set.subset_union_left ?_
  refine Q_tors (K_mono hED) (fun y hy => tors P hD hE ?_ hy) (hb _ _ hD hZ Set.diff_subset hdd)
  intro g hg
  by_cases hgH : g ∈ H
  · obtain ⟨j, hj⟩ := hinf (N • g - u) (H.sub_mem (H.nsmul_mem hgH _) hu)
    refine ⟨j • v, single_nsmul_notMem hv j, Or.inr ⟨H.add_mem (H.nsmul_mem hvH _) hgH, ?_⟩⟩
    obtain ⟨N', rfl⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by omega⟩
    have := M.add_mem (M.nsmul_mem (M.nsmul_mem v.2 j) N') hj
    convert this using 1
    rw [AddSubmonoidClass.coe_nsmul]
    simp only [add_smul, one_smul, smul_add]; abel
  · exact ⟨0, one_notMem, Or.inl (by simpa using ⟨hg, hgH⟩)⟩

theorem FD_inf {H : AddSubgroup G} {J : Finset (G →+ ℤ)} {v : G} (h : FD M H J v) :
    ∀ x ∈ H, ∃ j : ℕ, j • v + x ∈ M := by
  intro x hx
  obtain ⟨W, hW0, hW⟩ := bd J (fun σ => σ x)
  refine ⟨W.toNat, ?_⟩
  rw [h.cut _ (H.add_mem (H.nsmul_mem h.vH _) hx)]
  intro σ hσ
  have h1 := (abs_le.mp (hW σ hσ)).1
  have h2 := h.vpos σ hσ
  rw [map_add, map_nsmul, nsmul_eq_mul, Int.toNat_of_nonneg hW0]
  nlinarith

theorem FD_vM {H : AddSubgroup G} {J : Finset (G →+ ℤ)} {v : G} (h : FD M H J v) : v ∈ M :=
  (h.cut v h.vH).mpr fun σ hσ => (h.vpos σ hσ).le

variable (P) in
def FG' : AddSubgroup G :=
  AddSubgroup.closure {g | ∃ m : M, (m : G) = g ∧ AddMonoidAlgebra.single m (1 : k) ∉ P}

theorem FG'_le {H : AddSubgroup G}
    (hF : ∀ m : M, AddMonoidAlgebra.single m (1 : k) ∉ P → (m : G) ∈ H) : FG' P ≤ H := by
  rw [FG', AddSubgroup.closure_le]
  rintro _ ⟨m, rfl, hm⟩
  exact hF m hm

theorem FG'_eq {H : AddSubgroup G} {J : Finset (G →+ ℤ)} {v : G} (h : FD M H J v)
    (hF : ∀ m : M, AddMonoidAlgebra.single m (1 : k) ∉ P → (m : G) ∈ H)
    (hv : AddMonoidAlgebra.single (⟨v, FD_vM h⟩ : M) (1 : k) ∉ P) : H = FG' P := by
  refine le_antisymm (fun x hx => ?_) (FG'_le hF)
  obtain ⟨j, hj⟩ := FD_inf h x hx
  have hjH : j • v + x ∈ H := H.add_mem (H.nsmul_mem h.vH _) hx
  obtain ⟨i, hi⟩ := FD_inf h _ (H.neg_mem hjH)
  have h1 := single_nsmul_notMem hv i
  have h2 : i • (⟨v, FD_vM h⟩ : M) = ⟨_, hj⟩ + ⟨_, hi⟩ := by
    ext1
    change i • v = (j • v + x) + (i • v + -(j • v + x)); abel
  rw [h2, single_add_mem_iff, not_or] at h1
  have m1 : j • v + x ∈ FG' P := AddSubgroup.subset_closure ⟨_, rfl, h1.1⟩
  have m2 : j • v ∈ FG' P := AddSubgroup.subset_closure ⟨_, rfl, single_nsmul_notMem hv j⟩
  have := (FG' P).sub_mem m1 m2
  simpa using this

theorem exists_facet {H : AddSubgroup G} {J : Finset (G →+ ℤ)} {v : G} (h : FD M H J v)
    (hF : ∀ m : M, AddMonoidAlgebra.single m (1 : k) ∉ P → (m : G) ∈ H)
    (hv : AddMonoidAlgebra.single (⟨v, FD_vM h⟩ : M) (1 : k) ∈ P) :
    ∃ σ ∈ J, ∀ m : M, AddMonoidAlgebra.single m (1 : k) ∉ P → σ m = 0 := by
  classical
  by_contra hno
  push Not at hno
  choose! f hf hf' using hno
  have hnn : ∀ σ ∈ J, ∀ τ ∈ J, 0 ≤ τ (f σ) := fun σ hσ τ hτ =>
    (h.cut _ (hF _ (hf σ hσ))).mp (f σ).2 τ hτ
  have hsum : ∀ T ⊆ J, AddMonoidAlgebra.single (∑ σ ∈ T, f σ) (1 : k) ∉ P := by
    intro T
    induction T using Finset.induction_on with
    | empty => intro _; rw [Finset.sum_empty]; exact one_notMem
    | insert a T ha ih =>
      intro hT
      rw [Finset.sum_insert ha, single_add_mem_iff, not_or]
      exact ⟨hf a (hT (Finset.mem_insert_self _ _)),
        ih fun x hx => hT (Finset.mem_insert_of_mem hx)⟩
  set F := ∑ σ ∈ J, f σ with hFdef
  have hFP := hsum J (Finset.Subset.refl J)
  have hpos : ∀ τ ∈ J, 1 ≤ τ F := by
    intro τ hτ
    have e : τ F = ∑ σ ∈ J, τ (f σ) := by
      rw [hFdef, AddSubmonoid.coe_finset_sum, map_sum]
    have h1 : τ (f τ) ≤ ∑ σ ∈ J, τ (f σ) :=
      Finset.single_le_sum (f := fun σ => τ (f σ)) (fun σ hσ => hnn σ hσ τ hτ) hτ
    have h2 := hnn τ hτ τ hτ
    have h3 := hf' τ hτ
    omega
  obtain ⟨V, hV0, hV⟩ := bd J (fun σ => σ v)
  have hmem : V.toNat • (F : G) - v ∈ M := by
    rw [h.cut _ (H.sub_mem (H.nsmul_mem (hF _ hFP) _) h.vH)]
    intro σ hσ
    have h1 := (abs_le.mp (hV σ hσ)).2
    have h2 := hpos σ hσ
    rw [map_sub, map_nsmul, nsmul_eq_mul, Int.toNat_of_nonneg hV0]
    nlinarith
  have h1 := single_nsmul_notMem hFP V.toNat
  have h2 : V.toNat • F = (⟨v, FD_vM h⟩ : M) + ⟨_, hmem⟩ := by
    ext1
    rw [AddSubmonoidClass.coe_nsmul]
    change _ = v + (V.toNat • (F : G) - v); abel
  rw [h2, single_add_mem_iff, not_or] at h1
  exact h1.1 hv

theorem finrank_mono' [AddGroup.FG G] {A B : AddSubgroup G} (h : A ≤ B) :
    finrank ℤ A ≤ finrank ℤ B := by
  have : Module.Finite ℤ G := Module.Finite.iff_addGroup_fg.mpr inferInstance
  exact Submodule.finrank_mono (R := ℤ) (s := AddSubgroup.toIntSubmodule A)
    (t := AddSubgroup.toIntSubmodule B) h

theorem main_ind [AddGroup.FG G] [IsNoetherianRing (AddMonoidAlgebra k M)] (b : ℕ)
    (hb : ∀ (H : AddSubgroup G) (J : Finset (G →+ ℤ)) (v : G) (h : FD M H J v),
      (∀ m : M, AddMonoidAlgebra.single m (1 : k) ∉ P → (m : G) ∈ H) →
      AddMonoidAlgebra.single (⟨v, FD_vM h⟩ : M) (1 : k) ∉ P →
      ∀ u ∈ H, ∀ N : ℕ, 0 < N → Good P b (Cset M H u N)) :
    ∀ (r : ℕ) (H : AddSubgroup G) (J : Finset (G →+ ℤ)) (v : G), FD M H J v →
      (∀ m : M, AddMonoidAlgebra.single m (1 : k) ∉ P → (m : G) ∈ H) → finrank ℤ H = r →
      ∀ n : ℕ, n + finrank ℤ (FG' P) = b + r →
      ∀ u ∈ H, ∀ N : ℕ, 0 < N → Good P n (Cset M H u N) := by
  classical
  intro r
  induction r with
  | zero =>
    intro H J v h hF hr n hn u hu N hN
    by_cases hv : AddMonoidAlgebra.single (⟨v, FD_vM h⟩ : M) (1 : k) ∈ P
    · exfalso
      obtain ⟨σ, hσ, _⟩ := exists_facet h hF hv
      have := finrank_facet (σ := σ) h.vH (h.vpos σ hσ).ne'
      omega
    · have e := FG'_eq h hF hv
      rw [← e, hr] at hn
      have : n = b := by omega
      rw [this]; exact hb H J v h hF hv u hu N hN
  | succ r ih =>
    intro H J0 v h0 hF hr n hn u0 hu0 N0 hN0
    by_cases hv0 : AddMonoidAlgebra.single (⟨v, FD_vM h0⟩ : M) (1 : k) ∈ P
    swap
    · have e := FG'_eq h0 hF hv0
      rw [← e, hr] at hn
      have : n = b := by omega
      rw [this]; exact hb H J0 v h0 hF hv0 u0 hu0 N0 hN0
    obtain ⟨J, h, hi⟩ := exists_irr h0
    have hv : AddMonoidAlgebra.single (⟨v, FD_vM h⟩ : M) (1 : k) ∈ P := hv0
    have hrk : ∀ σ ∈ J, finrank ℤ ↥(H ⊓ σ.ker) = r := by
      intro σ hσ
      have := finrank_facet (σ := σ) h.vH (h.vpos σ hσ).ne'
      omega
    -- `n` is positive
    obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := by
      obtain ⟨σ, hσ, hs⟩ := exists_facet h hF hv
      have h1 : FG' P ≤ H ⊓ σ.ker := FG'_le fun m hm => ⟨hF m hm, hs m hm⟩
      have h2 := finrank_mono' h1
      rw [hrk σ hσ] at h2
      exact ⟨n - 1, by omega⟩
    obtain ⟨u, hu, N, hN, hset, hNv, hgen⟩ := exists_generic h hi hu0 hN0
    rw [← hset]
    let Z := hull M (H : Set G) \ H
    let C : ℕ → Set G := fun s => Cset M H (u + s • v) N
    have hvM := FD_vM h
    have hCZ : ∀ s t, (Z ∪ C s) \ (Z ∪ C t) = C s \ C t := by
      intro s t
      ext d
      constructor
      · rintro ⟨h1 | h1, h2⟩
        · exact absurd (Or.inl h1) h2
        · exact ⟨h1, fun h3 => h2 (Or.inr h3)⟩
      · rintro ⟨h1, h2⟩
        exact ⟨Or.inr h1, fun h3 => h3.elim (fun h4 => h4.2 h1.1) h2⟩
    have hdec : ∀ s, C (s + 1) ⊆ C s := by
      rintro s m ⟨hm, hm'⟩
      refine ⟨hm, ?_⟩
      have := M.add_mem hvM hm'
      convert this using 1
      simp only [add_smul, one_smul]; abel
    have hanti : ∀ s, C s ⊆ C 0 := by
      intro s
      induction s with
      | zero => exact Set.Subset.refl _
      | succ s ihs => exact (hdec s).trans ihs
    have hlayer : ∀ s, Good P n' (C s \ C (s + 1)) := by
      intro s
      rcases layer h hu hN hNv hgen s with he | ⟨σ, hσ, g, hg, u', hu', N', hN', hL⟩
      · change Good P n' (Cset M H (u + s • v) N \ Cset M H (u + (s + 1) • v) N)
        rw [he]
        exact good_zero (by simp)
      · refine good_trans (C := Cset M (H ⊓ σ.ker) u' N') g ?_ hL
        by_cases hFs : ∀ m : M, AddMonoidAlgebra.single m (1 : k) ∉ P → (m : G) ∈ H ⊓ σ.ker
        · obtain ⟨p, hp⟩ := facet_FD h hi hσ
          exact ih _ _ p hp hFs (hrk σ hσ) n' (by omega) u' hu' N' hN'
        · push Not at hFs
          obtain ⟨m, hm, hm'⟩ := hFs
          refine good_zero fun c hc => ⟨m, hm, fun h' => hm' ?_⟩
          have := (H ⊓ σ.ker).sub_mem h'.1 hc.1
          simpa using this
    have hall : ∀ s, Good P n' (C 0 \ C s) := by
      intro s
      induction s with
      | zero => rw [Set.diff_self]; exact good_zero (by simp)
      | succ s ihs =>
        rw [← hCZ] at ihs ⊢
        refine good_split (ZC_stab h.face _ _) (ZC_stab h.face _ _) (ZC_stab h.face _ _)
          (Set.union_subset_union_right _ (hdec s)) (Set.union_subset_union_right _ (hanti s)) ihs ?_
        have := hlayer s
        rw [← hCZ] at this
        exact this
    have hC0 : Cset M H u N = C 0 := by simp only [C, zero_smul, add_zero]
    have hZ0 : (Z ∪ C 0) \ Z = C 0 := by
      ext d
      constructor
      · rintro ⟨h1 | h1, h2⟩
        · exact absurd h1 h2
        · exact h1
      · intro h1; exact ⟨Or.inr h1, fun h2 => h2.2 h1.1⟩
    have hCN : C 0 \ {m | m - v ∈ C 0} = C 0 \ C N := by
      have : {m | m - v ∈ C 0} = C N := by
        ext m
        simp only [C, Cset, Set.mem_setOf_eq, zero_smul, add_zero]
        have e : N • (m - v) - u = N • m - (u + N • v) := by rw [smul_sub]; abel
        rw [e]
        refine and_congr_left fun _ => ⟨fun h1 => ?_, fun h1 => H.sub_mem h1 h.vH⟩
        have := H.add_mem h1 h.vH
        simpa using this
      rw [this]
    obtain ⟨W, hW0, hW⟩ := bd J (fun σ => σ u)
    have key := good_smul (P := P) (n := n') (D := Z ∪ C 0) (D' := Z) (ZC_stab h.face _ _)
      (Z_stab h.face) ⟨v, hvM⟩ hv
    rw [hZ0] at key
    rw [hC0]
    refine key (fun c hc => Cset_add hvM h.vH hc) (W.toNat • v) ?_ (hCN ▸ hall N)
    intro c hc
    rw [← hC0] at hc
    rw [h.cut _ (H.add_mem (H.nsmul_mem h.vH _) hc.1)]
    intro σ hσ
    have h1 := (abs_le.mp (hW σ hσ)).1
    have h2 := h.vpos σ hσ
    have h3 := (h.cut _ (H.sub_mem (H.nsmul_mem hc.1 _) hu)).mp hc.2 σ hσ
    rw [map_sub, map_nsmul, nsmul_eq_mul] at h3
    rw [map_add, map_nsmul, nsmul_eq_mul, Int.toNat_of_nonneg hW0]
    have hN1 : (1 : ℤ) ≤ N := by exact_mod_cast hN
    have h4 : -W ≤ σ c := by
      by_contra h5
      push Not at h5
      nlinarith
    nlinarith

end grp

section final
universe u w

theorem add_main (k : Type u) [CommRing k] [IsDedekindDomain k] (G : Type w) [AddCommGroup G]
    (M : AddSubmonoid G) (S : Finset G) (hS : AddSubmonoid.closure (S : Set G) = M)
    (hgp : AddSubgroup.closure (M : Set G) = ⊤)
    (hsat : ∀ (x : G) (n : ℕ), 0 < n → n • x ∈ M → x ∈ M) :
    IsCohenMacaulay (AddMonoidAlgebra k M) := by
  classical
  have hGfg : AddGroup.FG G := by
    refine ⟨⟨S, ?_⟩⟩
    rw [eq_top_iff, ← hgp, AddSubgroup.closure_le]
    have : M ≤ (AddSubgroup.closure (S : Set G)).toAddSubmonoid := by
      rw [← hS, AddSubmonoid.closure_le]
      exact AddSubgroup.subset_closure
    exact this
  have hMfg : AddMonoid.FG M := (AddMonoid.fg_iff_addSubmonoid_fg M).mpr ⟨S, hS⟩
  have hN : IsNoetherianRing (AddMonoidAlgebra k M) := Algebra.FiniteType.isNoetherianRing k _
  refine ⟨hN, fun P hP => ?_⟩
  obtain ⟨J, v, h⟩ := exists_top_FD S hS hgp hsat
  have hFin : Module.Finite ℤ G := Module.Finite.iff_addGroup_fg.mpr inferInstance
  obtain ⟨b, hb⟩ : ∃ b : ℕ, ∀ (H : AddSubgroup G) (J : Finset (G →+ ℤ)) (v : G) (h : FD M H J v),
      (∀ m : M, AddMonoidAlgebra.single m (1 : k) ∉ P → (m : G) ∈ H) →
      AddMonoidAlgebra.single (⟨v, FD_vM h⟩ : M) (1 : k) ∉ P →
      ∀ u ∈ H, ∀ N : ℕ, 0 < N → Good P b (Cset M H u N) := by
    by_cases hex : ∃ (H : AddSubgroup G) (J : Finset (G →+ ℤ)) (v : G) (h : FD M H J v),
      (∀ m : M, AddMonoidAlgebra.single m (1 : k) ∉ P → (m : G) ∈ H) ∧
      AddMonoidAlgebra.single (⟨v, FD_vM h⟩ : M) (1 : k) ∉ P
    · obtain ⟨H, J, v, h, hF, hv⟩ := hex
      have hHf : Module.Finite ℤ H :=
        inferInstanceAs (Module.Finite ℤ (AddSubgroup.toIntSubmodule H))
      have hHfg : AddGroup.FG H := Module.Finite.iff_addGroup_fg.mp hHf
      obtain ⟨b, hb⟩ := good_base (P := P) h.face ⟨v, FD_vM h⟩ h.vH (FD_inf h) hv hF
        (isCM_group k (isCM_dedekind k) H)
      refine ⟨b, ?_⟩
      intro H' J' v' h' hF' hv' u hu N hN
      have e : H' = H := (FG'_eq h' hF' hv').trans (FG'_eq h hF hv).symm
      subst e
      exact good_base_shift h.face ⟨v, FD_vM h⟩ h.vH (FD_inf h) hv hb hu hN
    · refine ⟨0, fun H J v h hF hv => ?_⟩
      exact absurd ⟨H, J, v, h, hF, hv⟩ hex
  have hle : finrank ℤ (FG' P) ≤ finrank ℤ (⊤ : AddSubgroup G) := finrank_mono' le_top
  have g := main_ind b hb _ ⊤ J v h (fun _ _ => trivial) rfl
    (b + finrank ℤ (⊤ : AddSubgroup G) - finrank ℤ (FG' P)) (by omega) 0 trivial 1 one_pos
  generalize b + finrank ℤ (⊤ : AddSubgroup G) - finrank ℤ (FG' P) = n at g
  have hset : Cset M ⊤ 0 1 = (M : Set G) \ ∅ := by
    ext m; simp [Cset]
  have hE : Stab M (∅ : Set G) := fun _ _ _ hd => hd.elim
  have h1 := g (M : Set G) ∅ M_stab hE (Set.empty_subset _) hset.symm
  have hmem : ∀ r : AddMonoidAlgebra k M,
      algebraMap (AddMonoidAlgebra k M) (AddMonoidAlgebra k G) r ∈ K k M (M : Set G) := by
    intro r
    rw [Algebra.algebraMap_eq_smul_one]
    refine Submodule.smul_mem _ _ ?_
    rw [mem_K M_stab]
    intro g hg
    have : g = 0 := by
      by_contra hne
      apply hg
      rw [AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne hne]
    rw [this]; exact M.zero_mem
  let f : AddMonoidAlgebra k M →ₗ[AddMonoidAlgebra k M] Q (K k M (∅ : Set G)) (K k M (M : Set G)) :=
    (Submodule.mkQ _).comp ((Algebra.linearMap (AddMonoidAlgebra k M)
      (AddMonoidAlgebra k G)).codRestrict _ hmem)
  apply cm_of_CMn (n := n)
  refine CMn_equiv (LinearEquiv.ofBijective f ⟨?_, ?_⟩).symm h1
  · rw [injective_iff_map_eq_zero]
    intro r hr
    have h2 : algebraMap (AddMonoidAlgebra k M) (AddMonoidAlgebra k G) r ∈ K k M (∅ : Set G) :=
      (Q_mk_eq_zero _).mp hr
    rw [mem_K hE] at h2
    have h3 : algebraMap (AddMonoidAlgebra k M) (AddMonoidAlgebra k G) r = 0 := by
      ext g
      by_contra h4
      exact h2 g h4
    exact AddMonoidAlgebra.mapDomain_injective (f := M.subtype) Subtype.val_injective
      (h3.trans (map_zero (algebraMap (AddMonoidAlgebra k M) (AddMonoidAlgebra k G))).symm)
  · intro y
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    obtain ⟨r, hr⟩ := K_M_le x.2
    refine ⟨r, ?_⟩
    change Submodule.Quotient.mk _ = _
    congr 1
    ext1
    exact hr

theorem mul_main (k : Type u) [CommRing k] [IsDedekindDomain k] (G : Type w) [CommGroup G]
    (M : Submonoid G) (hfg : ∃ generators : Finset G, Submonoid.closure (generators : Set G) = M)
    (hgp : Subgroup.closure (M : Set G) = ⊤)
    (hsat : ∀ (x : G) (n : ℕ), 0 < n → x ^ n ∈ M → x ∈ M) :
    IsCohenMacaulay (MonoidAlgebra k M) := by
  classical
  obtain ⟨S, hS⟩ := hfg
  let M' : AddSubmonoid (Additive G) := Submonoid.toAddSubmonoid M
  have h1 : AddSubmonoid.closure ((S.map Additive.ofMul.toEmbedding : Finset (Additive G)) :
      Set (Additive G)) = M' := by
    have := congrArg Submonoid.toAddSubmonoid hS
    rw [Submonoid.toAddSubmonoid_closure] at this
    refine Eq.trans ?_ this
    congr 1
    ext x
    simp only [Finset.coe_map, Set.mem_image, Finset.mem_coe, Set.mem_preimage]
    constructor
    · rintro ⟨y, hy, rfl⟩; exact hy
    · intro hx; exact ⟨_, hx, rfl⟩
  have h2 : AddSubgroup.closure (M' : Set (Additive G)) = ⊤ := by
    have := congrArg Subgroup.toAddSubgroup hgp
    rw [Subgroup.toAddSubgroup_closure] at this
    exact this.trans (map_top _)
  have h3 := add_main k (Additive G) M' _ h1 h2 (fun x n hn hx => hsat (Additive.toMul x) n hn hx)
  let e : Additive M ≃+ M' :=
    { toFun := fun x => ⟨Additive.ofMul ((Additive.toMul x : M) : G), (Additive.toMul x).2⟩
      invFun := fun x => Additive.ofMul ⟨Additive.toMul x.1, x.2⟩
      left_inv := fun x => rfl
      right_inv := fun x => rfl
      map_add' := fun x y => rfl }
  exact isCM_equiv (((MonoidAlgebra.toAdditive k M).trans
    (AddMonoidAlgebra.domCongr k k e).toRingEquiv).symm) h3

end final

end OMA.P_mo_167385

theorem OMA.solution : type_of% @OMA.S_mo_167385.main := by
  intro k _ _ G _ M hfg hgp hsat
  exact OMA.P_mo_167385.mul_main k G M hfg hgp hsat
