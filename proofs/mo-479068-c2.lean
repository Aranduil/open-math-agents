import OMAStatements.S_mo_479068_c2

namespace OMA.P_mo_479068_c2

open OMA.S_mo_479068_c2

/-! ### Section 1: Basic properties of finite-dimensional local K-algebras with residue field K -/

section LocalCore

private lemma ideal_fg (K : Type) {A : Type} [Field K] [CommRing A] [Algebra K A]
    [Module.Finite K A] (I : Ideal A) : I.FG := by
  have : IsNoetherian K A := inferInstance
  have : IsNoetherian A A := isNoetherian_of_tower (R := K) (S := A) (M := A) inferInstance
  exact IsNoetherian.noetherian I

private lemma finrank_quot_add_finrank_ideal {K A : Type} [Field K] [CommRing A] [Algebra K A]
    [Module.Finite K A] (I : Ideal A) :
    Module.finrank K (A ⧸ I) + Module.finrank K (I.restrictScalars K) = Module.finrank K A := by
  let f : A →ₗ[K] A ⧸ I := (Ideal.Quotient.mkₐ K I).toLinearMap
  have hsurj : Function.Surjective f := Ideal.Quotient.mk_surjective
  have hker : LinearMap.ker f = I.restrictScalars K := by
    ext x
    change Ideal.Quotient.mk I x = 0 ↔ x ∈ I
    exact Ideal.Quotient.eq_zero_iff_mem
  have hrange : LinearMap.range f = ⊤ := LinearMap.range_eq_top.mpr hsurj
  have h := LinearMap.finrank_range_add_finrank_ker f
  rw [hrange, hker, finrank_top] at h
  exact h

private lemma finite_quot_ideal {K A : Type} [Field K] [CommRing A] [Algebra K A]
    [Module.Finite K A] (I : Ideal A) : Module.Finite K (A ⧸ I) :=
  Module.Finite.of_surjective (Ideal.Quotient.mkₐ K I).toLinearMap Ideal.Quotient.mk_surjective

private lemma eq_of_le_of_finrank_eq_ideal {K A : Type} [Field K] [CommRing A] [Algebra K A]
    [Module.Finite K A] {I J : Ideal A} (hle : I ≤ J)
    (heq : Module.finrank K (I.restrictScalars K) = Module.finrank K (J.restrictScalars K)) :
    I = J := by
  have hsub : I.restrictScalars K = J.restrictScalars K :=
    Submodule.eq_of_le_of_finrank_eq hle heq
  ext x
  exact SetLike.ext_iff.mp hsub x

private lemma finrank_lt_of_lt_ideal (K : Type) {A : Type} [Field K] [CommRing A] [Algebra K A]
    [Module.Finite K A] {I J : Ideal A} (hlt : I < J) :
    Module.finrank K (I.restrictScalars K) < Module.finrank K (J.restrictScalars K) := by
  have hle : I.restrictScalars K ≤ J.restrictScalars K := hlt.le
  have hle_fr : Module.finrank K (I.restrictScalars K) ≤ Module.finrank K (J.restrictScalars K) :=
    Submodule.finrank_mono hle
  rcases eq_or_lt_of_le hle_fr with heq | hlt_fr
  · exact absurd (eq_of_le_of_finrank_eq_ideal hlt.le heq) hlt.ne
  · exact hlt_fr

private lemma exists_sub_mem_maximalIdeal {K A : Type} [Field K] [CommRing A] [Algebra K A]
    [Module.Finite K A] [IsLocalRing A]
    (hm1 : Module.finrank K (A ⧸ IsLocalRing.maximalIdeal A) = 1) (a : A) :
    ∃ c : K, a - algebraMap K A c ∈ IsLocalRing.maximalIdeal A := by
  set m := IsLocalRing.maximalIdeal A
  have hm_max : m.IsMaximal := IsLocalRing.maximalIdeal.isMaximal A
  have : Nontrivial (A ⧸ m) := Ideal.Quotient.nontrivial_iff.mpr hm_max.ne_top
  have : Module.Finite K (A ⧸ m) := finite_quot_ideal m
  let f : K →ₗ[K] A ⧸ m := Algebra.linearMap K (A ⧸ m)
  have hinj : Function.Injective f := RingHom.injective (algebraMap K (A ⧸ m))
  have hfr : Module.finrank K K = Module.finrank K (A ⧸ m) := by
    rw [Module.finrank_self, hm1]
  have hsurj : Function.Surjective f :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfr).mp hinj
  obtain ⟨c, hc⟩ := hsurj (Ideal.Quotient.mk m a)
  refine ⟨c, ?_⟩
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero]
  have hmk : Ideal.Quotient.mk m (algebraMap K A c) = f c := rfl
  rw [hmk, hc]

private lemma maximalIdeal_le_jacobson_bot {A : Type} [CommRing A] [IsLocalRing A] :
    IsLocalRing.maximalIdeal A ≤ Ideal.jacobson (⊥ : Ideal A) := by
  rw [Ideal.jacobson]
  refine le_sInf ?_
  rintro J ⟨_, hJ⟩
  rw [IsLocalRing.eq_maximalIdeal hJ]

private lemma maximalIdeal_nilpotent (K : Type) {A : Type} [Field K] [CommRing A] [Algebra K A]
    [Module.Finite K A] [IsLocalRing A] :
    ∃ L : ℕ, IsLocalRing.maximalIdeal A ^ L = ⊥ := by
  set m := IsLocalRing.maximalIdeal A
  let f : ℕ → ℕ := fun n => Module.finrank K ((m ^ n).restrictScalars K)
  have hanti : ∀ n, f (n + 1) ≤ f n := fun n =>
    Submodule.finrank_mono (show (m ^ (n + 1)).restrictScalars K ≤ (m ^ n).restrictScalars K from
      Ideal.pow_le_pow_right (Nat.le_succ n))
  have hex : ∃ k, f (k + 1) = f k := by
    by_contra h
    push Not at h
    have hlt : ∀ n, f (n + 1) < f n := fun n => lt_of_le_of_ne (hanti n) (h n)
    have hbound : ∀ n, f n + n ≤ f 0 := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        have h1 := hlt n
        omega
    have h0 := hbound (f 0 + 1)
    omega
  obtain ⟨k, hk⟩ := hex
  have heq : m ^ (k + 1) = m ^ k :=
    eq_of_le_of_finrank_eq_ideal (Ideal.pow_le_pow_right (Nat.le_succ k)) hk
  refine ⟨k, ?_⟩
  apply Submodule.eq_bot_of_le_smul_of_le_jacobson_bot m (m ^ k) (ideal_fg K (m ^ k)) _
    maximalIdeal_le_jacobson_bot
  rw [smul_eq_mul, ← pow_succ', heq]

/-! ### Section 2: Uniserial modules are cyclic and finite-dimensional -/

private lemma isUniserial_iff_ideals {A : Type} [CommRing A] (I : Ideal A) :
    IsUniserial A (A ⧸ I) ↔
      ∀ J₁ J₂ : Ideal A, I ≤ J₁ → I ≤ J₂ → J₁ ≤ J₂ ∨ J₂ ≤ J₁ := by
  constructor
  · intro hU J₁ J₂ h₁ h₂
    let e := Submodule.comapMkQRelIso I
    have h := hU (e.symm ⟨J₁, h₁⟩) (e.symm ⟨J₂, h₂⟩)
    rcases h with hle | hle
    · left
      exact (e.symm.le_iff_le).mp hle
    · right
      exact (e.symm.le_iff_le).mp hle
  · intro hI P Q
    let e := Submodule.comapMkQRelIso I
    rcases hI (e P).1 (e Q).1 (e P).2 (e Q).2 with hle | hle
    · left
      exact (e.le_iff_le).mp hle
    · right
      exact (e.le_iff_le).mp hle

private lemma isUniserial_of_linearEquiv {A M N : Type} [CommRing A]
    [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]
    (e : M ≃ₗ[A] N) (hM : IsUniserial A M) :
    IsUniserial A N := by
  intro P Q
  rcases hM (P.comap e.toLinearMap) (Q.comap e.toLinearMap) with hle | hle
  · left
    intro x hx
    have h1 : e.symm x ∈ P.comap e.toLinearMap := by
      simp [Submodule.mem_comap, hx]
    have h2 := hle h1
    simpa [Submodule.mem_comap] using h2
  · right
    intro x hx
    have h1 : e.symm x ∈ Q.comap e.toLinearMap := by
      simp [Submodule.mem_comap, hx]
    have h2 := hle h1
    simpa [Submodule.mem_comap] using h2

private lemma exists_cyclic_quotient_of_isUniserial {K A M : Type}
    [Field K] [CommRing A] [Algebra K A] [Module.Finite K A]
    [AddCommGroup M] [Module K M] [Module A M] [IsScalarTower K A M]
    (hU : IsUniserial A M) :
    ∃ I : Ideal A, Nonempty ((A ⧸ I) ≃ₗ[A] M) ∧
      Module.Finite K M ∧
      IsUniserial A (A ⧸ I) ∧
      Module.finrank K M = Module.finrank K (A ⧸ I) := by
  classical
  let spanMap : M → (A →ₗ[K] M) := fun x =>
    { toFun := fun a => a • x
      map_add' := fun a b => add_smul a b x
      map_smul' := fun c a => by
        simp [smul_assoc] }
  have hrange : ∀ x : M, (Submodule.span A ({x} : Set M)).restrictScalars K =
      LinearMap.range (spanMap x) := by
    intro x
    ext y
    change y ∈ Submodule.span A ({x} : Set M) ↔ ∃ a : A, a • x = y
    exact Submodule.mem_span_singleton
  have hfin : ∀ x : M, Module.Finite K ((Submodule.span A ({x} : Set M)).restrictScalars K) := by
    intro x
    rw [hrange x]
    exact Module.Finite.range (spanMap x)
  have hleA : ∀ x : M,
      Module.finrank K ((Submodule.span A ({x} : Set M)).restrictScalars K) ≤
        Module.finrank K A := by
    intro x
    rw [hrange x]
    exact LinearMap.finrank_range_le (spanMap x)
  let P : ℕ → Prop := fun d =>
    ∃ x : M, Module.finrank K ((Submodule.span A ({x} : Set M)).restrictScalars K) = d
  have hP0 : P 0 := by
    refine ⟨0, ?_⟩
    have hbot : (Submodule.span A ({(0 : M)} : Set M)).restrictScalars K = ⊥ := by
      simp
    rw [hbot, finrank_bot]
  let dmax : ℕ := Nat.findGreatest P (Module.finrank K A)
  have hdmax_mem : P dmax := Nat.findGreatest_spec (Nat.zero_le _) hP0
  obtain ⟨v, hv⟩ := hdmax_mem
  have hmax : ∀ x : M,
      Module.finrank K ((Submodule.span A ({x} : Set M)).restrictScalars K) ≤
        Module.finrank K ((Submodule.span A ({v} : Set M)).restrictScalars K) := by
    intro x
    rw [hv]
    exact Nat.le_findGreatest (hleA x) ⟨x, rfl⟩
  have hspan_top : Submodule.span A ({v} : Set M) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    rcases hU (Submodule.span A ({x} : Set M)) (Submodule.span A ({v} : Set M)) with hle | hle
    · exact hle (Submodule.subset_span (Set.mem_singleton x))
    · have := hfin x
      have := hfin v
      have hfr_le :
          Module.finrank K ((Submodule.span A ({v} : Set M)).restrictScalars K) ≤
            Module.finrank K ((Submodule.span A ({x} : Set M)).restrictScalars K) :=
        Submodule.finrank_mono (show (Submodule.span A ({v} : Set M)).restrictScalars K ≤
          (Submodule.span A ({x} : Set M)).restrictScalars K from hle)
      have hfr_eq :
          Module.finrank K ((Submodule.span A ({v} : Set M)).restrictScalars K) =
            Module.finrank K ((Submodule.span A ({x} : Set M)).restrictScalars K) :=
        le_antisymm hfr_le (hmax x)
      have heq : (Submodule.span A ({v} : Set M)).restrictScalars K =
          (Submodule.span A ({x} : Set M)).restrictScalars K :=
        Submodule.eq_of_le_of_finrank_eq hle hfr_eq
      have hx : x ∈ (Submodule.span A ({x} : Set M)).restrictScalars K :=
        Submodule.subset_span (Set.mem_singleton x)
      rw [← heq] at hx
      exact hx
  let f : A →ₗ[A] M := LinearMap.toSpanSingleton A M v
  have hf_surj : Function.Surjective f := by
    intro y
    have hy : y ∈ Submodule.span A ({v} : Set M) := by
      rw [hspan_top]
      trivial
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hy
    exact ⟨a, rfl⟩
  let I : Ideal A := LinearMap.ker f
  let e : (A ⧸ I) ≃ₗ[A] M := LinearMap.quotKerEquivOfSurjective f hf_surj
  have : Module.Finite K (A ⧸ I) := finite_quot_ideal I
  let eK : (A ⧸ I) ≃ₗ[K] M := e.restrictScalars K
  refine ⟨I, ⟨e⟩, Module.Finite.equiv eK, isUniserial_of_linearEquiv e.symm hU, ?_⟩
  exact eK.finrank_eq.symm

/-! ### Section 3: Key Uniserial Generator Lemma and Filtration -/

private lemma exists_mem_iSup_eq_of_isUniserial {A : Type} {ι : Type*} [CommRing A] {I : Ideal A}
    (hU : IsUniserial A (A ⧸ I)) (T : Finset ι) (hT : T.Nonempty)
    (f : ι → Ideal A) (hf : ∀ i ∈ T, I ≤ f i) :
    ∃ i ∈ T, (⨆ j ∈ T, f j) = f i := by
  classical
  induction hT using Finset.Nonempty.cons_induction with
  | singleton a =>
    refine ⟨a, Finset.mem_singleton_self a, ?_⟩
    simp
  | cons a s ha hs ih =>
    have hfs : ∀ i ∈ s, I ≤ f i := fun i hi => hf i (Finset.mem_cons_of_mem hi)
    obtain ⟨b, hb_mem, hb_eq⟩ := ih hfs
    have hsup : (⨆ j ∈ Finset.cons a s ha, f j) = f a ⊔ ⨆ j ∈ s, f j := by
      simp [iSup_or, iSup_sup_eq]
    rw [hsup, hb_eq]
    have hcomp := (isUniserial_iff_ideals I).mp hU (f a) (f b)
      (hf a (Finset.mem_cons_self a s)) (hfs b hb_mem)
    rcases hcomp with hle | hle
    · refine ⟨b, Finset.mem_cons_of_mem hb_mem, sup_eq_right.mpr hle⟩
    · refine ⟨a, Finset.mem_cons_self a s, sup_eq_left.mpr hle⟩

private lemma exists_gen_maximalIdeal_of_isUniserial {A : Type} [CommRing A] [IsLocalRing A]
    {I : Ideal A} (hU : IsUniserial A (A ⧸ I)) (hI : I ≠ ⊤)
    (S : Finset A) (hS : Ideal.span (S : Set A) = IsLocalRing.maximalIdeal A)
    (hSne : S.Nonempty) :
    ∃ g ∈ S, IsLocalRing.maximalIdeal A = Ideal.span ({g} : Set A) ⊔ I := by
  set m := IsLocalRing.maximalIdeal A
  have hIm : I ≤ m := IsLocalRing.le_maximalIdeal hI
  let f : A → Ideal A := fun g => Ideal.span ({g} : Set A) ⊔ I
  have hf : ∀ g ∈ S, I ≤ f g := fun g _ => le_sup_right
  obtain ⟨g, hgS, hgeq⟩ := exists_mem_iSup_eq_of_isUniserial hU S hSne f hf
  refine ⟨g, hgS, ?_⟩
  change m = f g
  rw [← hgeq]
  apply le_antisymm
  · rw [← hS, Ideal.span_le]
    intro x hx
    have hx' : x ∈ f x := Submodule.mem_sup_left (Ideal.subset_span (Set.mem_singleton x))
    exact le_iSup₂ (f := fun j (_ : j ∈ S) => f j) x hx hx'
  · refine iSup₂_le ?_
    intro x hx
    refine sup_le ?_ hIm
    rw [Ideal.span_le, Set.singleton_subset_iff, ← hS]
    exact Ideal.subset_span hx

private lemma exists_gen_maximalIdeal_any (K : Type) {A : Type} [Field K] [CommRing A]
    [Algebra K A] [Module.Finite K A] [IsLocalRing A]
    {I : Ideal A} (hU : IsUniserial A (A ⧸ I)) (hI : I ≠ ⊤) :
    ∃ g ∈ IsLocalRing.maximalIdeal A,
      IsLocalRing.maximalIdeal A = Ideal.span ({g} : Set A) ⊔ I := by
  set m := IsLocalRing.maximalIdeal A
  obtain ⟨S, hS⟩ := ideal_fg K m
  rcases S.eq_empty_or_nonempty with rfl | hSne
  · refine ⟨0, m.zero_mem, ?_⟩
    have hm_bot : m = ⊥ := by
      rw [← hS]
      simp
    have hI_bot : I = ⊥ := le_bot_iff.mp (hm_bot ▸ IsLocalRing.le_maximalIdeal hI)
    simp [hm_bot, hI_bot]
  · obtain ⟨g, hgS, hgeq⟩ := exists_gen_maximalIdeal_of_isUniserial hU hI S hS hSne
    refine ⟨g, ?_, hgeq⟩
    rw [← hS]
    exact Ideal.subset_span hgS

private lemma pow_sup_eq_span_pow_sup {A : Type} [CommRing A] [IsLocalRing A]
    {I : Ideal A} {g : A}
    (hg : g ∈ IsLocalRing.maximalIdeal A)
    (hgen : IsLocalRing.maximalIdeal A = Ideal.span ({g} : Set A) ⊔ I) :
    ∀ k : ℕ, IsLocalRing.maximalIdeal A ^ k ⊔ I = Ideal.span ({g ^ k} : Set A) ⊔ I := by
  set m := IsLocalRing.maximalIdeal A
  intro k
  induction k with
  | zero =>
    simp
  | succ k ih =>
    apply le_antisymm
    · refine sup_le ?_ le_sup_right
      rw [pow_succ', Ideal.mul_le]
      intro x hx y hy
      have hx' : x ∈ Ideal.span ({g} : Set A) ⊔ I := hgen ▸ hx
      have hy' : y ∈ Ideal.span ({g ^ k} : Set A) ⊔ I := by
        rw [← ih]
        exact Submodule.mem_sup_left hy
      obtain ⟨x₁, hx₁, i₁, hi₁, rfl⟩ := Submodule.mem_sup.mp hx'
      obtain ⟨y₁, hy₁, i₂, hi₂, rfl⟩ := Submodule.mem_sup.mp hy'
      obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp hx₁
      obtain ⟨s, rfl⟩ := Ideal.mem_span_singleton'.mp hy₁
      have hcalc : (r * g + i₁) * (s * g ^ k + i₂) =
          (r * s) * g ^ (k + 1) + (r * g * i₂ + i₁ * (s * g ^ k) + i₁ * i₂) := by
        rw [pow_succ']
        ring
      rw [hcalc]
      refine Submodule.add_mem _ ?_ ?_
      · exact Submodule.mem_sup_left (Ideal.mem_span_singleton'.mpr ⟨r * s, rfl⟩)
      · exact Submodule.mem_sup_right
          (I.add_mem (I.add_mem (I.mul_mem_left _ hi₂) (I.mul_mem_right _ hi₁))
            (I.mul_mem_left _ hi₂))
    · refine sup_le ?_ le_sup_right
      rw [Ideal.span_le, Set.singleton_subset_iff]
      exact Submodule.mem_sup_left (Ideal.pow_mem_pow hg (k + 1))

private lemma pow_sup_le_spanK_sup_next {K A : Type} [Field K] [CommRing A] [Algebra K A]
    [Module.Finite K A] [IsLocalRing A]
    (hm1 : Module.finrank K (A ⧸ IsLocalRing.maximalIdeal A) = 1)
    {I : Ideal A} {g : A}
    (hg : g ∈ IsLocalRing.maximalIdeal A)
    (hgen : IsLocalRing.maximalIdeal A = Ideal.span ({g} : Set A) ⊔ I)
    (k : ℕ) :
    (IsLocalRing.maximalIdeal A ^ k ⊔ I).restrictScalars K ≤
      Submodule.span K ({g ^ k} : Set A) ⊔
        (IsLocalRing.maximalIdeal A ^ (k + 1) ⊔ I).restrictScalars K := by
  set m := IsLocalRing.maximalIdeal A
  intro x hx
  have hx' : x ∈ Ideal.span ({g ^ k} : Set A) ⊔ I := by
    rw [← pow_sup_eq_span_pow_sup hg hgen k]
    exact hx
  obtain ⟨y, hy, i, hi, rfl⟩ := Submodule.mem_sup.mp hx'
  obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.mp hy
  obtain ⟨c, hc⟩ := exists_sub_mem_maximalIdeal hm1 a
  set r := a - algebraMap K A c
  have ha : a = algebraMap K A c + r := by
    simp [r]
  have hdecomp : a * g ^ k + i = c • (g ^ k) + (r * g ^ k + i) := by
    rw [ha, add_mul, Algebra.smul_def, add_assoc]
  rw [hdecomp]
  refine Submodule.add_mem _ ?_ ?_
  · exact Submodule.mem_sup_left (Submodule.smul_mem _ c (Submodule.subset_span (Set.mem_singleton _)))
  · refine Submodule.mem_sup_right ?_
    change r * g ^ k + i ∈ m ^ (k + 1) ⊔ I
    refine Submodule.add_mem _ ?_ (Submodule.mem_sup_right hi)
    rw [pow_succ']
    exact Submodule.mem_sup_left (Ideal.mul_mem_mul hc (Ideal.pow_mem_pow hg k))

private lemma finrank_pow_sup_step {K A : Type} [Field K] [CommRing A] [Algebra K A]
    [Module.Finite K A] [IsLocalRing A]
    (hm1 : Module.finrank K (A ⧸ IsLocalRing.maximalIdeal A) = 1)
    {I : Ideal A} {g : A}
    (hg : g ∈ IsLocalRing.maximalIdeal A)
    (hgen : IsLocalRing.maximalIdeal A = Ideal.span ({g} : Set A) ⊔ I)
    (k : ℕ) :
    Module.finrank K ((IsLocalRing.maximalIdeal A ^ k ⊔ I).restrictScalars K) ≤
      Module.finrank K ((IsLocalRing.maximalIdeal A ^ (k + 1) ⊔ I).restrictScalars K) + 1 := by
  set m := IsLocalRing.maximalIdeal A
  let P : Submodule K A := Submodule.span K ({g ^ k} : Set A)
  let Q : Submodule K A := (m ^ (k + 1) ⊔ I).restrictScalars K
  have hle : (m ^ k ⊔ I).restrictScalars K ≤ P ⊔ Q :=
    pow_sup_le_spanK_sup_next hm1 hg hgen k
  have h1 : Module.finrank K ↥((m ^ k ⊔ I).restrictScalars K) ≤ Module.finrank K ↥(P ⊔ Q) :=
    Submodule.finrank_mono hle
  have h2 := Submodule.finrank_sup_add_finrank_inf_eq P Q
  have h3 : Module.finrank K ↥P ≤ 1 := by
    by_cases h0 : g ^ k = 0
    · have hbot : P = ⊥ := by simp [P, h0]
      rw [hbot, finrank_bot]
      omega
    · rw [show P = Submodule.span K ({g ^ k} : Set A) from rfl, finrank_span_singleton h0]
  have hQ : Module.finrank K ↥Q = Module.finrank K ↥((m ^ (k + 1) ⊔ I).restrictScalars K) := rfl
  omega

private lemma finrank_top_le_pow_sup_add {K A : Type} [Field K] [CommRing A] [Algebra K A]
    [Module.Finite K A] [IsLocalRing A]
    (hm1 : Module.finrank K (A ⧸ IsLocalRing.maximalIdeal A) = 1)
    {I : Ideal A} {g : A}
    (hg : g ∈ IsLocalRing.maximalIdeal A)
    (hgen : IsLocalRing.maximalIdeal A = Ideal.span ({g} : Set A) ⊔ I) :
    ∀ k : ℕ, Module.finrank K A ≤
      Module.finrank K ((IsLocalRing.maximalIdeal A ^ k ⊔ I).restrictScalars K) + k := by
  intro k
  induction k with
  | zero =>
    have htop : (IsLocalRing.maximalIdeal A ^ 0 ⊔ I).restrictScalars K = (⊤ : Submodule K A) := by
      simp
    rw [htop, finrank_top]
    omega
  | succ k ih =>
    have hstep := finrank_pow_sup_step hm1 hg hgen k
    omega

private lemma pow_sup_eq_self_of_step_eq (K : Type) {A : Type} [Field K] [CommRing A]
    [Algebra K A] [Module.Finite K A] [IsLocalRing A] (I : Ideal A) {k : ℕ}
    (h : IsLocalRing.maximalIdeal A ^ k ⊔ I = IsLocalRing.maximalIdeal A ^ (k + 1) ⊔ I) :
    IsLocalRing.maximalIdeal A ^ k ⊔ I = I := by
  set m := IsLocalRing.maximalIdeal A
  have hstep : ∀ n : ℕ, m ^ (k + n) ⊔ I = m ^ k ⊔ I := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      apply le_antisymm
      · refine sup_le ?_ le_sup_right
        exact le_trans (Ideal.pow_le_pow_right (Nat.le_add_right k (n + 1))) le_sup_left
      · rw [← ih]
        refine sup_le ?_ le_sup_right
        have hk_le : m ^ k ≤ m ^ (k + 1) ⊔ I := by
          rw [← h]
          exact le_sup_left
        have hmul : m ^ n * m ^ k ≤ m ^ n * (m ^ (k + 1) ⊔ I) := Ideal.mul_mono_right hk_le
        have hpow1 : m ^ n * m ^ k = m ^ (k + n) := by
          rw [← pow_add, add_comm]
        rw [hpow1] at hmul
        refine le_trans hmul ?_
        rw [Ideal.mul_sup]
        refine sup_le ?_ ?_
        · have hpow2 : m ^ n * m ^ (k + 1) = m ^ (k + (n + 1)) := by
            rw [← pow_add]
            congr 1
            omega
          rw [hpow2]
          exact le_sup_left
        · exact Ideal.mul_le.mpr fun _ _ y hy => Submodule.mem_sup_right (I.mul_mem_left _ hy)
  obtain ⟨L, hL⟩ := maximalIdeal_nilpotent K (A := A)
  have hL0 : m ^ (k + L) = ⊥ := by
    rw [pow_add, hL, ← Ideal.zero_eq_bot, mul_zero]
  have hEq := hstep L
  rw [hL0, bot_sup_eq] at hEq
  exact hEq.symm

private lemma pow_sup_eq_ideal_at_finrank {K A : Type} [Field K] [CommRing A] [Algebra K A]
    [Module.Finite K A] [IsLocalRing A]
    (hm1 : Module.finrank K (A ⧸ IsLocalRing.maximalIdeal A) = 1)
    {I : Ideal A} {g : A}
    (hg : g ∈ IsLocalRing.maximalIdeal A)
    (hgen : IsLocalRing.maximalIdeal A = Ideal.span ({g} : Set A) ⊔ I) :
    IsLocalRing.maximalIdeal A ^ (Module.finrank K (A ⧸ I)) ⊔ I = I := by
  set m := IsLocalRing.maximalIdeal A
  set d := Module.finrank K (A ⧸ I)
  by_contra hne
  have hlt_all : ∀ k ≤ d, m ^ k ⊔ I ≠ I := by
    intro k hk heq
    apply hne
    apply le_antisymm _ le_sup_right
    refine sup_le ?_ le_rfl
    have h1 : m ^ d ≤ m ^ k := Ideal.pow_le_pow_right hk
    exact le_trans h1 (heq ▸ le_sup_left)
  have hstrict : ∀ k < d,
      Module.finrank K ((m ^ (k + 1) ⊔ I).restrictScalars K) + 1 =
        Module.finrank K ((m ^ k ⊔ I).restrictScalars K) := by
    intro k hk
    have hle : m ^ (k + 1) ⊔ I ≤ m ^ k ⊔ I :=
      sup_le (le_trans (Ideal.pow_le_pow_right (Nat.le_succ k)) le_sup_left) le_sup_right
    have hne_step : m ^ (k + 1) ⊔ I ≠ m ^ k ⊔ I := fun heq =>
      hlt_all k (le_of_lt hk) (pow_sup_eq_self_of_step_eq K I heq.symm)
    have hfr_lt := finrank_lt_of_lt_ideal K (lt_of_le_of_ne hle hne_step)
    have hfr_step : Module.finrank K ((m ^ k ⊔ I).restrictScalars K) ≤
        Module.finrank K ((m ^ (k + 1) ⊔ I).restrictScalars K) + 1 :=
      finrank_pow_sup_step hm1 hg hgen k
    omega
  have hsum : ∀ k ≤ d,
      Module.finrank K ((m ^ k ⊔ I).restrictScalars K) + k = Module.finrank K A := by
    intro k hk
    induction k with
    | zero =>
      have htop : (m ^ 0 ⊔ I).restrictScalars K = (⊤ : Submodule K A) := by simp
      rw [htop, finrank_top]
      omega
    | succ k ih =>
      have h1 := ih (Nat.le_of_succ_le hk)
      have h2 := hstrict k (Nat.lt_of_succ_le hk)
      omega
  have hd_eq := hsum d le_rfl
  have hI_lt : I < m ^ d ⊔ I := lt_of_le_of_ne le_sup_right (Ne.symm hne)
  have hI_fr_lt := finrank_lt_of_lt_ideal K hI_lt
  have htot := finrank_quot_add_finrank_ideal (K := K) I
  omega

private lemma top_le_spanK_pows_sup {K A : Type} [Field K] [CommRing A] [Algebra K A]
    [Module.Finite K A] [IsLocalRing A]
    (hm1 : Module.finrank K (A ⧸ IsLocalRing.maximalIdeal A) = 1)
    {I : Ideal A} {g : A}
    (hg : g ∈ IsLocalRing.maximalIdeal A)
    (hgen : IsLocalRing.maximalIdeal A = Ideal.span ({g} : Set A) ⊔ I) :
    ∀ k : ℕ, (⊤ : Submodule K A) ≤
      Submodule.span K (Set.range (fun i : Fin k => g ^ (i : ℕ))) ⊔
        (IsLocalRing.maximalIdeal A ^ k ⊔ I).restrictScalars K := by
  set m := IsLocalRing.maximalIdeal A
  intro k
  induction k with
  | zero =>
    have htop : (m ^ 0 ⊔ I).restrictScalars K = (⊤ : Submodule K A) := by simp
    rw [htop]
    exact le_sup_right
  | succ k ih =>
    refine le_trans ih ?_
    refine sup_le ?_ ?_
    · refine le_trans ?_ le_sup_left
      refine Submodule.span_mono ?_
      rintro _ ⟨i, rfl⟩
      exact ⟨i.castSucc, rfl⟩
    · refine le_trans (pow_sup_le_spanK_sup_next hm1 hg hgen k) ?_
      refine sup_le ?_ le_sup_right
      refine le_trans ?_ le_sup_left
      rw [Submodule.span_le, Set.singleton_subset_iff]
      exact Submodule.subset_span ⟨Fin.last k, rfl⟩

end LocalCore

/-! ### Section 4: Properties of `truncUniv K d` -/

section TruncUniv

variable {K : Type} [Field K]

private lemma truncUniv_linearEquiv (d : ℕ) :
    Nonempty (truncUniv K d ≃ₗ[K] (Fin d → K)) := by
  let ev : Polynomial K →ₗ[K] (Fin d → K) :=
    { toFun := fun p i => p.coeff i.1
      map_add' := fun p q => by
        ext i
        exact Polynomial.coeff_add p q i.1
      map_smul' := fun c p => by
        ext i
        exact Polynomial.coeff_smul c p i.1 }
  have hsurj : Function.Surjective ev := by
    intro v
    refine ⟨∑ i : Fin d, Polynomial.monomial i.1 (v i), ?_⟩
    ext j
    simp [ev, Polynomial.coeff_monomial, Fin.val_inj]
  have hker : LinearMap.ker ev =
      (Ideal.span ({Polynomial.X ^ d} : Set (Polynomial K))).restrictScalars K := by
    ext p
    rw [LinearMap.mem_ker]
    change (fun i : Fin d => p.coeff i.1) = 0 ↔
      p ∈ Ideal.span ({Polynomial.X ^ d} : Set (Polynomial K))
    rw [funext_iff, Ideal.mem_span_singleton, Polynomial.X_pow_dvd_iff]
    constructor
    · intro h n hn
      exact h ⟨n, hn⟩
    · intro h i
      exact h i.1 i.2
  let qK : Polynomial K →ₗ[K] truncUniv K d :=
    (Ideal.Quotient.mkₐ K (Ideal.span ({Polynomial.X ^ d} : Set (Polynomial K)))).toLinearMap
  have hqK_surj : Function.Surjective qK := Ideal.Quotient.mk_surjective
  have hqK_ker : LinearMap.ker qK =
      (Ideal.span ({Polynomial.X ^ d} : Set (Polynomial K))).restrictScalars K := by
    ext p
    change Ideal.Quotient.mk _ p = 0 ↔ _
    exact Ideal.Quotient.eq_zero_iff_mem
  let e1 : (Polynomial K ⧸ LinearMap.ker qK) ≃ₗ[K] truncUniv K d :=
    LinearMap.quotKerEquivOfSurjective qK hqK_surj
  let e2 : (Polynomial K ⧸ LinearMap.ker ev) ≃ₗ[K] (Fin d → K) :=
    LinearMap.quotKerEquivOfSurjective ev hsurj
  let eEq : (Polynomial K ⧸ LinearMap.ker qK) ≃ₗ[K] (Polynomial K ⧸ LinearMap.ker ev) :=
    Submodule.quotEquivOfEq _ _ (hqK_ker.trans hker.symm)
  exact ⟨e1.symm.trans (eEq.trans e2)⟩

private lemma truncUniv_finite (d : ℕ) : Module.Finite K (truncUniv K d) := by
  obtain ⟨e⟩ := truncUniv_linearEquiv (K := K) d
  exact Module.Finite.equiv e.symm

private lemma truncUniv_finrank (d : ℕ) : Module.finrank K (truncUniv K d) = d := by
  obtain ⟨e⟩ := truncUniv_linearEquiv (K := K) d
  rw [e.finrank_eq, Module.finrank_pi, Fintype.card_fin]

private lemma truncUniv_isUniserial (d : ℕ) :
    IsUniserial (truncUniv K d) (truncUniv K d) := by
  set I0 : Ideal (Polynomial K) := Ideal.span ({Polynomial.X ^ d} : Set (Polynomial K))
  intro P Q
  let q : Polynomial K →+* truncUniv K d := Ideal.Quotient.mk I0
  let J₁ : Ideal (Polynomial K) := Ideal.comap q P
  let J₂ : Ideal (Polynomial K) := Ideal.comap q Q
  have hI0_le : ∀ L : Ideal (truncUniv K d), I0 ≤ Ideal.comap q L := by
    intro L x hx
    change q x ∈ L
    have hx0 : q x = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hx
    rw [hx0]
    exact L.zero_mem
  have hpow : ∀ J : Ideal (Polynomial K), I0 ≤ J →
      ∃ k ≤ d, J = Ideal.span ({Polynomial.X ^ k} : Set (Polynomial K)) := by
    intro J hIJ
    obtain ⟨p, hp⟩ := Submodule.IsPrincipal.principal J
    have hdvd : p ∣ Polynomial.X ^ d := by
      have hx : Polynomial.X ^ d ∈ J := hIJ (Ideal.subset_span (Set.mem_singleton _))
      rw [hp] at hx
      exact Ideal.mem_span_singleton.mp hx
    obtain ⟨k, hk_le, hassoc⟩ := (dvd_prime_pow Polynomial.prime_X d).mp hdvd
    refine ⟨k, hk_le, ?_⟩
    rw [hp]
    exact Ideal.span_singleton_eq_span_singleton.mpr hassoc
  obtain ⟨k₁, _, hJ₁⟩ := hpow J₁ (hI0_le P)
  obtain ⟨k₂, _, hJ₂⟩ := hpow J₂ (hI0_le Q)
  have hmap : ∀ L : Ideal (truncUniv K d),
      ∀ y : truncUniv K d, y ∈ L ↔ ∃ x ∈ Ideal.comap q L, q x = y := by
    intro L y
    constructor
    · intro hy
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
      exact ⟨x, hy, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact hx
  rcases le_total k₁ k₂ with hle | hle
  · right
    intro y hy
    obtain ⟨x, hx, rfl⟩ := (hmap Q y).mp hy
    change x ∈ J₁
    rw [hJ₁, Ideal.mem_span_singleton]
    have hx2 : Polynomial.X ^ k₂ ∣ x := by
      change x ∈ J₂ at hx
      rw [hJ₂, Ideal.mem_span_singleton] at hx
      exact hx
    exact dvd_trans (pow_dvd_pow Polynomial.X hle) hx2
  · left
    intro y hy
    obtain ⟨x, hx, rfl⟩ := (hmap P y).mp hy
    change x ∈ J₂
    rw [hJ₂, Ideal.mem_span_singleton]
    have hx1 : Polynomial.X ^ k₁ ∣ x := by
      change x ∈ J₁ at hx
      rw [hJ₁, Ideal.mem_span_singleton] at hx
      exact hx
    exact dvd_trans (pow_dvd_pow Polynomial.X hle) hx1

end TruncUniv

/-! ### Section 5: Part 1 — Exact characterization of realizable uniserial dimensions -/

section Part1

private lemma exists_surj_truncUniv_of_ideal {K A : Type} [Field K] [CommRing A]
    [Algebra K A] [Module.Finite K A] [IsLocalRing A]
    (hm1 : Module.finrank K (A ⧸ IsLocalRing.maximalIdeal A) = 1)
    {I : Ideal A} (hU : IsUniserial A (A ⧸ I))
    (hd : 1 ≤ Module.finrank K (A ⧸ I)) :
    ∃ φ : A →ₐ[K] truncUniv K (Module.finrank K (A ⧸ I)), Function.Surjective φ := by
  set d := Module.finrank K (A ⧸ I)
  have hI : I ≠ ⊤ := by
    intro htop
    have : Subsingleton (A ⧸ I) := by
      rw [htop]
      exact Ideal.Quotient.subsingleton_iff.mpr rfl
    have h0 : Module.finrank K (A ⧸ I) = 0 := Module.finrank_zero_of_subsingleton
    omega
  obtain ⟨g, hg, hgen⟩ := exists_gen_maximalIdeal_any K hU hI
  have hpowI : IsLocalRing.maximalIdeal A ^ d ⊔ I = I :=
    pow_sup_eq_ideal_at_finrank hm1 hg hgen
  have hgd : g ^ d ∈ I := by
    rw [← hpowI]
    exact Submodule.mem_sup_left (Ideal.pow_mem_pow hg d)
  let ψ : Polynomial K →ₐ[K] A ⧸ I := Polynomial.aeval (Ideal.Quotient.mk I g)
  have hker_le : Ideal.span ({Polynomial.X ^ d} : Set (Polynomial K)) ≤ RingHom.ker ψ.toRingHom := by
    rw [Ideal.span_le, Set.singleton_subset_iff]
    change Polynomial.aeval (Ideal.Quotient.mk I g) (Polynomial.X ^ d) = 0
    rw [map_pow, Polynomial.aeval_X, ← map_pow, Ideal.Quotient.eq_zero_iff_mem]
    exact hgd
  let φbar : truncUniv K d →ₐ[K] A ⧸ I :=
    Ideal.Quotient.liftₐ (Ideal.span ({Polynomial.X ^ d} : Set (Polynomial K))) ψ
      (fun p hp => hker_le hp)
  have hsurj_ψ : Function.Surjective ψ := by
    intro y
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
    have ha : a ∈ Submodule.span K (Set.range (fun i : Fin d => g ^ (i : ℕ))) ⊔
        (IsLocalRing.maximalIdeal A ^ d ⊔ I).restrictScalars K :=
      top_le_spanK_pows_sup hm1 hg hgen d trivial
    rw [hpowI] at ha
    obtain ⟨u, hu, r, hr, har⟩ := Submodule.mem_sup.mp ha
    have hu_fin : u ∈ Submodule.span K (Set.range (fun i : Fin d => g ^ (i : ℕ))) := hu
    rw [Finsupp.mem_span_range_iff_exists_finsupp] at hu_fin
    obtain ⟨c, rfl⟩ := hu_fin
    refine ⟨∑ i : Fin d, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ), ?_⟩
    rw [map_sum]
    have hterm : ∀ i : Fin d,
        ψ (Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)) =
          c i • Ideal.Quotient.mk I (g ^ (i : ℕ)) := by
      intro i
      simp [ψ, Algebra.smul_def]
    simp_rw [hterm]
    have hmk_sum : ∑ i : Fin d, c i • Ideal.Quotient.mk I (g ^ (i : ℕ)) =
        Ideal.Quotient.mk I (∑ i : Fin d, c i • g ^ (i : ℕ)) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Ideal.Quotient.mkₐ_eq_mk K I, map_smul]
    rw [hmk_sum, ← har, map_add, Ideal.Quotient.eq_zero_iff_mem.mpr hr, add_zero]
    congr 1
    exact (Finsupp.sum_fintype c (fun i x => x • g ^ (i : ℕ)) (fun _ => zero_smul K _)).symm
  have hsurj_bar : Function.Surjective φbar := by
    intro y
    obtain ⟨p, rfl⟩ := hsurj_ψ y
    exact ⟨Ideal.Quotient.mk _ p, rfl⟩
  have : Module.Finite K (truncUniv K d) := truncUniv_finite d
  have : Module.Finite K (A ⧸ I) := finite_quot_ideal I
  have hfr : Module.finrank K (truncUniv K d) = Module.finrank K (A ⧸ I) :=
    truncUniv_finrank d
  have hinj_bar : Function.Injective φbar :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfr (f := φbar.toLinearMap)).mpr hsurj_bar
  let e : truncUniv K d ≃ₐ[K] A ⧸ I := AlgEquiv.ofBijective φbar ⟨hinj_bar, hsurj_bar⟩
  refine ⟨e.symm.toAlgHom.comp (Ideal.Quotient.mkₐ K I), ?_⟩
  exact e.symm.surjective.comp Ideal.Quotient.mk_surjective

private lemma exists_ideal_of_surj_truncUniv {K A : Type} [Field K] [CommRing A]
    [Algebra K A] {d : ℕ}
    (φ : A →ₐ[K] truncUniv K d) (hφ : Function.Surjective φ) :
    ∃ I : Ideal A, IsUniserial A (A ⧸ I) ∧ Module.finrank K (A ⧸ I) = d := by
  let I : Ideal A := RingHom.ker φ.toRingHom
  let e : (A ⧸ I) ≃ₐ[K] truncUniv K d := Ideal.quotientKerAlgEquivOfSurjective hφ
  refine ⟨I, ?_, ?_⟩
  · rw [isUniserial_iff_ideals]
    intro J₁ J₂ h₁ h₂
    let L₁ : Ideal (truncUniv K d) := Ideal.map φ.toRingHom J₁
    let L₂ : Ideal (truncUniv K d) := Ideal.map φ.toRingHom J₂
    have hcomap : ∀ J : Ideal A, I ≤ J → Ideal.comap φ.toRingHom (Ideal.map φ.toRingHom J) = J := by
      intro J hIJ
      ext x
      rw [Ideal.mem_comap, Ideal.mem_map_iff_of_surjective φ.toRingHom hφ]
      constructor
      · rintro ⟨y, hy, hxy⟩
        have hxy' : φ y = φ x := hxy
        have hdiff : x - y ∈ I := by
          change φ (x - y) = 0
          rw [map_sub, hxy', sub_self]
        have hadd : y + (x - y) ∈ J := J.add_mem hy (hIJ hdiff)
        simpa using hadd
      · intro hx
        exact ⟨x, hx, rfl⟩
    rcases truncUniv_isUniserial (K := K) d L₁ L₂ with hle | hle
    · left
      rw [← hcomap J₁ h₁, ← hcomap J₂ h₂]
      exact Ideal.comap_mono hle
    · right
      rw [← hcomap J₁ h₁, ← hcomap J₂ h₂]
      exact Ideal.comap_mono hle
  · rw [e.toLinearEquiv.finrank_eq, truncUniv_finrank]

private theorem part1 :
    ∀ (K A : Type) [Field K] [CommRing A] [Algebra K A] [Module.Finite K A] [IsLocalRing A],
      Module.finrank K (A ⧸ IsLocalRing.maximalIdeal A) = 1 →
      (∀ (M : Type) [AddCommGroup M] [Module K M] [Module A M] [IsScalarTower K A M],
        IsUniserial A M →
        Module.Finite K M ∧
        (1 ≤ Module.finrank K M →
          ∃ φ : A →ₐ[K] truncUniv K (Module.finrank K M), Function.Surjective φ)) ∧
      (∀ d : ℕ, 1 ≤ d →
        ((∃ I : Ideal A, IsUniserial A (A ⧸ I) ∧ Module.finrank K (A ⧸ I) = d) ↔
          ∃ φ : A →ₐ[K] truncUniv K d, Function.Surjective φ)) := by
  intro K A _ _ _ _ _ hm1
  constructor
  · intro M _ _ _ _ hU
    obtain ⟨I, _, hfinM, hUI, hfr⟩ := exists_cyclic_quotient_of_isUniserial (K := K) hU
    refine ⟨hfinM, fun hd => ?_⟩
    rw [hfr] at hd ⊢
    exact exists_surj_truncUniv_of_ideal hm1 hUI hd
  · intro d hd
    constructor
    · rintro ⟨I, hUI, hfr⟩
      rw [← hfr] at hd ⊢
      exact exists_surj_truncUniv_of_ideal hm1 hUI hd
    · rintro ⟨φ, hφ⟩
      exact exists_ideal_of_surj_truncUniv φ hφ

end Part1

/-! ### Section 6: Part 2 — Generating-set nilpotency bound -/

section Part2

private theorem part2 :
    ∀ (K A : Type) [Field K] [CommRing A] [Algebra K A] [Module.Finite K A] [IsLocalRing A]
      (S : Finset A) (N : ℕ),
      Module.finrank K (A ⧸ IsLocalRing.maximalIdeal A) = 1 →
      Ideal.span (S : Set A) = IsLocalRing.maximalIdeal A →
      1 ≤ N →
      (∀ g ∈ S, g ^ N = 0) →
      ∀ (M : Type) [AddCommGroup M] [Module K M] [Module A M] [IsScalarTower K A M],
        IsUniserial A M →
        Module.Finite K M ∧ Module.finrank K M ≤ N := by
  intro K A _ _ _ _ _ S N hm1 hS hN hnil M _ _ _ _ hU
  obtain ⟨I, _, hfinM, hUI, hfr⟩ := exists_cyclic_quotient_of_isUniserial (K := K) hU
  refine ⟨hfinM, ?_⟩
  rw [hfr]
  by_cases hI : I = ⊤
  · have : Subsingleton (A ⧸ I) := by
      rw [hI]
      exact Ideal.Quotient.subsingleton_iff.mpr rfl
    rw [Module.finrank_zero_of_subsingleton]
    omega
  · rcases S.eq_empty_or_nonempty with rfl | hSne
    · have hm_bot : IsLocalRing.maximalIdeal A = ⊥ := by
        rw [← hS]
        simp
      have hI_eq : I = IsLocalRing.maximalIdeal A := by
        apply le_antisymm (IsLocalRing.le_maximalIdeal hI)
        rw [hm_bot]
        exact bot_le
      rw [hI_eq, hm1]
      exact hN
    · obtain ⟨g, hgS, hgen⟩ := exists_gen_maximalIdeal_of_isUniserial hUI hI S hS hSne
      have hg : g ∈ IsLocalRing.maximalIdeal A := by
        rw [← hS]
        exact Ideal.subset_span hgS
      have hpowN : IsLocalRing.maximalIdeal A ^ N ⊔ I = I := by
        rw [pow_sup_eq_span_pow_sup hg hgen N, hnil g hgS]
        simp
      have hbound := finrank_top_le_pow_sup_add hm1 hg hgen N
      rw [hpowN] at hbound
      have htot := finrank_quot_add_finrank_ideal (K := K) I
      omega

end Part2

/-! ### Section 7: Part 3 — Exact answer for `K[x, y] / (x^n, y^n)` -/

section Part3

private noncomputable abbrev bivarIdeal (K : Type) [Field K] (n : ℕ) :
    Ideal (MvPolynomial (Fin 2) K) :=
  Ideal.span ({MvPolynomial.X (0 : Fin 2) ^ n, MvPolynomial.X (1 : Fin 2) ^ n} :
    Set (MvPolynomial (Fin 2) K))

private lemma fin2_finsupp_eq (a b c d : ℕ)
    (h : Finsupp.single (0 : Fin 2) a + Finsupp.single (1 : Fin 2) b =
      Finsupp.single (0 : Fin 2) c + Finsupp.single (1 : Fin 2) d) :
    a = c ∧ b = d := by
  have h0 := DFunLike.congr_fun h 0
  have h1 := DFunLike.congr_fun h 1
  simp at h0 h1
  exact ⟨h0, h1⟩

private lemma bivar_linearEquiv (K : Type) [Field K] (n : ℕ) :
    Nonempty (truncBivar K n ≃ₗ[K] (Fin n × Fin n → K)) := by
  let deg : Fin n × Fin n → (Fin 2 →₀ ℕ) := fun ij =>
    Finsupp.single (0 : Fin 2) ij.1.1 + Finsupp.single (1 : Fin 2) ij.2.1
  let ev : MvPolynomial (Fin 2) K →ₗ[K] (Fin n × Fin n → K) :=
    { toFun := fun p ij => MvPolynomial.coeff (deg ij) p
      map_add' := fun p q => by
        ext ij
        exact MvPolynomial.coeff_add (deg ij) p q
      map_smul' := fun c p => by
        ext ij
        exact MvPolynomial.coeff_smul (deg ij) c p }
  have hdeg_inj : Function.Injective deg := by
    intro ij₁ ij₂ h
    rcases fin2_finsupp_eq ij₁.1.1 ij₁.2.1 ij₂.1.1 ij₂.2.1 h with ⟨h1, h2⟩
    exact Prod.ext (Fin.ext h1) (Fin.ext h2)
  have hsurj : Function.Surjective ev := by
    intro v
    refine ⟨∑ ij : Fin n × Fin n, MvPolynomial.monomial (deg ij) (v ij), ?_⟩
    ext ab
    simp only [ev, LinearMap.coe_mk, AddHom.coe_mk, MvPolynomial.coeff_sum,
      MvPolynomial.coeff_monomial]
    rw [Finset.sum_eq_single ab]
    · simp
    · intro ij _ hij
      rw [if_neg]
      exact fun heq => hij (hdeg_inj heq)
    · intro hab
      exact absurd (Finset.mem_univ ab) hab
  have hker : LinearMap.ker ev = (bivarIdeal K n).restrictScalars K := by
    ext p
    rw [LinearMap.mem_ker]
    change (fun ij : Fin n × Fin n => MvPolynomial.coeff (deg ij) p) = 0 ↔ p ∈ bivarIdeal K n
    rw [funext_iff]
    constructor
    · intro hzero
      rw [MvPolynomial.as_sum p]
      refine Submodule.sum_mem _ fun d hd => ?_
      have hcoeff_ne : MvPolynomial.coeff d p ≠ 0 := MvPolynomial.mem_support_iff.mp hd
      have hnot : ¬ (d 0 < n ∧ d 1 < n) := by
        rintro ⟨h0, h1⟩
        have hdeq : d = deg (⟨d 0, h0⟩, ⟨d 1, h1⟩) := by
          ext i
          fin_cases i <;> simp [deg]
        rw [hdeq] at hcoeff_ne
        exact hcoeff_ne (hzero (⟨d 0, h0⟩, ⟨d 1, h1⟩))
      have hor : n ≤ d 0 ∨ n ≤ d 1 := by omega
      rcases hor with h0 | h1
      · have hle : Finsupp.single (0 : Fin 2) n ≤ d := by
          intro i
          fin_cases i
          · simpa using h0
          · simp
        have hmon : MvPolynomial.monomial d (MvPolynomial.coeff d p) =
            MvPolynomial.monomial (d - Finsupp.single 0 n) (MvPolynomial.coeff d p) *
              MvPolynomial.X (0 : Fin 2) ^ n := by
          rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul, mul_one,
            tsub_add_cancel_of_le hle]
        rw [hmon]
        exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert _ _))
      · have hle : Finsupp.single (1 : Fin 2) n ≤ d := by
          intro i
          fin_cases i
          · simp
          · simpa using h1
        have hmon : MvPolynomial.monomial d (MvPolynomial.coeff d p) =
            MvPolynomial.monomial (d - Finsupp.single 1 n) (MvPolynomial.coeff d p) *
              MvPolynomial.X (1 : Fin 2) ^ n := by
          rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul, mul_one,
            tsub_add_cancel_of_le hle]
        rw [hmon]
        exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert_of_mem _ rfl))
    · intro hp ij
      rw [bivarIdeal, Ideal.mem_span_pair] at hp
      obtain ⟨q₀, q₁, rfl⟩ := hp
      change MvPolynomial.coeff (deg ij)
        (q₀ * MvPolynomial.X (0 : Fin 2) ^ n + q₁ * MvPolynomial.X (1 : Fin 2) ^ n) = 0
      rw [MvPolynomial.coeff_add]
      have h0 : MvPolynomial.coeff (deg ij) (q₀ * MvPolynomial.X (0 : Fin 2) ^ n) = 0 := by
        rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_mul]
        refine Finset.sum_eq_zero fun x hx => ?_
        rw [MvPolynomial.coeff_monomial]
        split_ifs with hxb
        · exfalso
          have hsum : x.1 + x.2 = deg ij := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
          have hval := DFunLike.congr_fun hsum 0
          rw [← hxb] at hval
          simp [deg] at hval
          omega
        · ring
      have h1 : MvPolynomial.coeff (deg ij) (q₁ * MvPolynomial.X (1 : Fin 2) ^ n) = 0 := by
        rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_mul]
        refine Finset.sum_eq_zero fun x hx => ?_
        rw [MvPolynomial.coeff_monomial]
        split_ifs with hxb
        · exfalso
          have hsum : x.1 + x.2 = deg ij := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
          have hval := DFunLike.congr_fun hsum 1
          rw [← hxb] at hval
          simp [deg] at hval
          omega
        · ring
      rw [h0, h1, add_zero]
  let qK : MvPolynomial (Fin 2) K →ₗ[K] truncBivar K n :=
    (Ideal.Quotient.mkₐ K (bivarIdeal K n)).toLinearMap
  have hqK_surj : Function.Surjective qK := Ideal.Quotient.mk_surjective
  have hqK_ker : LinearMap.ker qK = (bivarIdeal K n).restrictScalars K := by
    ext p
    change Ideal.Quotient.mk _ p = 0 ↔ _
    exact Ideal.Quotient.eq_zero_iff_mem
  let e1 : (MvPolynomial (Fin 2) K ⧸ LinearMap.ker qK) ≃ₗ[K] truncBivar K n :=
    LinearMap.quotKerEquivOfSurjective qK hqK_surj
  let e2 : (MvPolynomial (Fin 2) K ⧸ LinearMap.ker ev) ≃ₗ[K] (Fin n × Fin n → K) :=
    LinearMap.quotKerEquivOfSurjective ev hsurj
  let eEq : (MvPolynomial (Fin 2) K ⧸ LinearMap.ker qK) ≃ₗ[K]
      (MvPolynomial (Fin 2) K ⧸ LinearMap.ker ev) :=
    Submodule.quotEquivOfEq _ _ (hqK_ker.trans hker.symm)
  exact ⟨e1.symm.trans (eEq.trans e2)⟩

private lemma bivar_finite (K : Type) [Field K] (n : ℕ) : Module.Finite K (truncBivar K n) := by
  obtain ⟨e⟩ := bivar_linearEquiv K n
  exact Module.Finite.equiv e.symm

private lemma bivar_finrank (K : Type) [Field K] (n : ℕ) :
    Module.finrank K (truncBivar K n) = n ^ 2 := by
  obtain ⟨e⟩ := bivar_linearEquiv K n
  rw [e.finrank_eq, Module.finrank_pi, Fintype.card_prod, Fintype.card_fin, sq]

private lemma bivar_local_data (K : Type) [Field K] (n : ℕ) (hn : 1 ≤ n) :
    ∃ (hL : IsLocalRing (truncBivar K n)),
      letI := hL
      Module.finrank K (truncBivar K n ⧸ IsLocalRing.maximalIdeal (truncBivar K n)) = 1 ∧
      Ideal.span
        ({Ideal.Quotient.mk (bivarIdeal K n) (MvPolynomial.X (0 : Fin 2)),
          Ideal.Quotient.mk (bivarIdeal K n) (MvPolynomial.X (1 : Fin 2))} :
          Set (truncBivar K n)) = IsLocalRing.maximalIdeal (truncBivar K n) := by
  let B := truncBivar K n
  let q : MvPolynomial (Fin 2) K →ₐ[K] B := Ideal.Quotient.mkₐ K (bivarIdeal K n)
  let xbar : B := q (MvPolynomial.X 0)
  let ybar : B := q (MvPolynomial.X 1)
  have hxn : xbar ^ n = 0 := by
    change Ideal.Quotient.mk (bivarIdeal K n) (MvPolynomial.X 0) ^ n = 0
    rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span (Set.mem_insert _ _)
  have hyn : ybar ^ n = 0 := by
    change Ideal.Quotient.mk (bivarIdeal K n) (MvPolynomial.X 1) ^ n = 0
    rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
  let c0 : MvPolynomial (Fin 2) K →ₐ[K] K := MvPolynomial.aeval (0 : Fin 2 → K)
  have hc0_ker : bivarIdeal K n ≤ RingHom.ker c0.toRingHom := by
    rw [bivarIdeal, Ideal.span_le]
    rintro p (rfl | rfl)
    · change c0 (MvPolynomial.X 0 ^ n) = 0
      rw [map_pow, MvPolynomial.aeval_X]
      exact zero_pow (by omega)
    · change c0 (MvPolynomial.X 1 ^ n) = 0
      rw [map_pow, MvPolynomial.aeval_X]
      exact zero_pow (by omega)
  let eps : B →ₐ[K] K := Ideal.Quotient.liftₐ (bivarIdeal K n) c0 (fun p hp => hc0_ker hp)
  have heps_surj : Function.Surjective eps := fun c => ⟨algebraMap K B c, by simp [eps]⟩
  let M0 : Ideal B := RingHom.ker eps.toRingHom
  have hM0_eq : M0 = Ideal.span ({xbar, ybar} : Set B) := by
    apply le_antisymm
    · intro a ha
      obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
      have hp0 : MvPolynomial.coeff 0 p = 0 := by
        have h : c0 p = 0 := ha
        rw [← MvPolynomial.constantCoeff_eq]
        simpa [c0, MvPolynomial.aeval_zero] using h
      rw [MvPolynomial.as_sum p, map_sum]
      refine Submodule.sum_mem _ fun d hd => ?_
      have hd_ne : d ≠ 0 := by
        intro h0
        subst h0
        exact MvPolynomial.mem_support_iff.mp hd hp0
      have hd_pos : 1 ≤ d 0 ∨ 1 ≤ d 1 := by
        by_contra h
        push Not at h
        apply hd_ne
        ext i
        fin_cases i <;> simp <;> omega
      rcases hd_pos with h0 | h1
      · have hle : Finsupp.single (0 : Fin 2) 1 ≤ d := by
          intro i
          fin_cases i
          · simpa using h0
          · simp
        have hmon : MvPolynomial.monomial d (MvPolynomial.coeff d p) =
            MvPolynomial.monomial (d - Finsupp.single 0 1) (MvPolynomial.coeff d p) *
              MvPolynomial.X (0 : Fin 2) := by
          rw [MvPolynomial.X, MvPolynomial.monomial_mul, mul_one, tsub_add_cancel_of_le hle]
        rw [hmon, map_mul]
        exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert _ _))
      · have hle : Finsupp.single (1 : Fin 2) 1 ≤ d := by
          intro i
          fin_cases i
          · simp
          · simpa using h1
        have hmon : MvPolynomial.monomial d (MvPolynomial.coeff d p) =
            MvPolynomial.monomial (d - Finsupp.single 1 1) (MvPolynomial.coeff d p) *
              MvPolynomial.X (1 : Fin 2) := by
          rw [MvPolynomial.X, MvPolynomial.monomial_mul, mul_one, tsub_add_cancel_of_le hle]
        rw [hmon, map_mul]
        exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert_of_mem _ rfl))
    · rw [Ideal.span_le]
      rintro a (rfl | rfl)
      · change c0 (MvPolynomial.X 0) = 0
        simp [c0]
      · change c0 (MvPolynomial.X 1) = 0
        simp [c0]
  have hM0_nil : ∀ r ∈ M0, IsNilpotent r := by
    have hle : M0 ≤ nilradical B := by
      rw [hM0_eq, Ideal.span_le]
      rintro a (rfl | rfl)
      · exact ⟨n, hxn⟩
      · exact ⟨n, hyn⟩
    exact fun r hr => hle hr
  have hunit_iff : ∀ a : B, IsUnit a ↔ a ∉ M0 := by
    intro a
    constructor
    · intro hu ha
      have h1 : eps a = 0 := ha
      have huK : IsUnit (eps a) := hu.map eps
      rw [h1] at huK
      exact not_isUnit_zero huK
    · intro ha
      have hc : eps a ≠ 0 := ha
      set c := eps a
      set r := a - algebraMap K B c
      have hr : r ∈ M0 := by
        change eps (a - algebraMap K B c) = 0
        simp [c]
      have hr_nil : IsNilpotent r := hM0_nil r hr
      have hu : IsUnit (algebraMap K B c) := (isUnit_iff_ne_zero.mpr hc).map (algebraMap K B)
      have ha_eq : a = algebraMap K B c + r := by simp [r]
      rw [ha_eq]
      exact hr_nil.isUnit_add_left_of_commute hu (Commute.all _ _)
  have hNontriv : Nontrivial B := by
    refine ⟨⟨0, 1, ?_⟩⟩
    intro h01
    have := congrArg eps h01
    simp at this
  have hLocal : IsLocalRing B := by
    refine IsLocalRing.of_nonunits_add ?_
    intro a b ha hb
    rw [mem_nonunits_iff, hunit_iff, not_not] at ha hb ⊢
    exact M0.add_mem ha hb
  let _ := hLocal
  have hmax_eq : IsLocalRing.maximalIdeal B = M0 := by
    ext a
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, hunit_iff, not_not]
  refine ⟨hLocal, ?_, ?_⟩
  · rw [hmax_eq]
    let e : (B ⧸ M0) ≃ₐ[K] K := Ideal.quotientKerAlgEquivOfSurjective heps_surj
    rw [e.toLinearEquiv.finrank_eq, Module.finrank_self]
  · rw [hmax_eq, hM0_eq]
    rfl

private theorem part3 :
    ∀ (K : Type) [Field K] (n : ℕ), 1 ≤ n →
      Module.finrank K (truncBivar K n) = n ^ 2 ∧
      (∀ (M : Type) [AddCommGroup M] [Module K M] [Module (truncBivar K n) M]
        [IsScalarTower K (truncBivar K n) M],
        IsUniserial (truncBivar K n) M →
        Module.Finite K M ∧ Module.finrank K M ≤ n) ∧
      (∃ I : Ideal (truncBivar K n),
        IsUniserial (truncBivar K n) (truncBivar K n ⧸ I) ∧
        Module.finrank K (truncBivar K n ⧸ I) = n) := by
  intro K _ n hn
  have : Module.Finite K (truncBivar K n) := bivar_finite K n
  obtain ⟨hLocal, hm1, hspan⟩ := bivar_local_data K n hn
  let _ := hLocal
  refine ⟨bivar_finrank K n, ?_, ?_⟩
  · intro M _ _ _ _ hU
    classical
    let xbar : truncBivar K n := Ideal.Quotient.mk (bivarIdeal K n) (MvPolynomial.X 0)
    let ybar : truncBivar K n := Ideal.Quotient.mk (bivarIdeal K n) (MvPolynomial.X 1)
    let S : Finset (truncBivar K n) := {xbar, ybar}
    have hS_coe : (S : Set (truncBivar K n)) = {xbar, ybar} := by
      simp [S]
    have hS_span : Ideal.span (S : Set (truncBivar K n)) = IsLocalRing.maximalIdeal (truncBivar K n) := by
      rw [hS_coe]
      exact hspan
    have hnil : ∀ g ∈ S, g ^ n = 0 := by
      intro g hg
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at hg
      rcases hg with rfl | rfl
      · change Ideal.Quotient.mk (bivarIdeal K n) (MvPolynomial.X 0) ^ n = 0
        rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
        exact Ideal.subset_span (Set.mem_insert _ _)
      · change Ideal.Quotient.mk (bivarIdeal K n) (MvPolynomial.X 1) ^ n = 0
        rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
        exact Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
    exact part2 K (truncBivar K n) S n hm1 hS_span hn hnil M hU
  · let π : MvPolynomial (Fin 2) K →ₐ[K] Polynomial K :=
      MvPolynomial.aeval ![Polynomial.X, (0 : Polynomial K)]
    let qUniv : Polynomial K →ₐ[K] truncUniv K n :=
      Ideal.Quotient.mkₐ K (Ideal.span ({Polynomial.X ^ n} : Set (Polynomial K)))
    let π' : MvPolynomial (Fin 2) K →ₐ[K] truncUniv K n := qUniv.comp π
    have hker : bivarIdeal K n ≤ RingHom.ker π'.toRingHom := by
      rw [bivarIdeal, Ideal.span_le]
      rintro p (rfl | rfl)
      · change qUniv (π (MvPolynomial.X 0 ^ n)) = 0
        rw [map_pow, MvPolynomial.aeval_X]
        change Ideal.Quotient.mk _ (Polynomial.X ^ n) = 0
        rw [Ideal.Quotient.eq_zero_iff_mem]
        exact Ideal.subset_span (Set.mem_singleton _)
      · change qUniv (π (MvPolynomial.X 1 ^ n)) = 0
        rw [map_pow, MvPolynomial.aeval_X]
        simp [zero_pow (by omega : n ≠ 0)]
    let φ : truncBivar K n →ₐ[K] truncUniv K n :=
      Ideal.Quotient.liftₐ (bivarIdeal K n) π' (fun p hp => hker hp)
    have hπ_surj : Function.Surjective π := by
      intro p
      refine ⟨Polynomial.aeval (MvPolynomial.X (0 : Fin 2)) p, ?_⟩
      have hcomp : π.comp (Polynomial.aeval (MvPolynomial.X (0 : Fin 2))) = AlgHom.id K _ := by
        apply Polynomial.algHom_ext
        simp [π]
      exact AlgHom.congr_fun hcomp p
    have hφ_surj : Function.Surjective φ := by
      intro z
      obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective z
      obtain ⟨P, rfl⟩ := hπ_surj p
      exact ⟨Ideal.Quotient.mk _ P, rfl⟩
    exact exists_ideal_of_surj_truncUniv φ hφ_surj

end Part3

/-! ### Section 8: Part 4 — Classification of uniserial local algebras and finiteness -/

section Part4

private lemma maximalIdeal_principal_of_finrank_le_two {K A : Type}
    [Field K] [CommRing A] [Algebra K A] [Module.Finite K A] [IsLocalRing A]
    (hm1 : Module.finrank K (A ⧸ IsLocalRing.maximalIdeal A) = 1)
    (hm2 : Module.finrank K (A ⧸ (IsLocalRing.maximalIdeal A ^ 2)) ≤ 2) :
    ∃ g ∈ IsLocalRing.maximalIdeal A,
      IsLocalRing.maximalIdeal A = Ideal.span ({g} : Set A) := by
  set m := IsLocalRing.maximalIdeal A
  have h1 := finrank_quot_add_finrank_ideal (K := K) m
  have h2 := finrank_quot_add_finrank_ideal (K := K) (m ^ 2)
  have hdiff : Module.finrank K (m.restrictScalars K) ≤
      Module.finrank K ((m ^ 2).restrictScalars K) + 1 := by omega
  by_cases heq : m ^ 2 = m
  · refine ⟨0, m.zero_mem, ?_⟩
    have hm_bot : m = ⊥ := by
      apply Submodule.eq_bot_of_le_smul_of_le_jacobson_bot m m (ideal_fg K m) _
        maximalIdeal_le_jacobson_bot
      rw [smul_eq_mul, ← sq, heq]
    simp [hm_bot]
  · have hlt : m ^ 2 < m := lt_of_le_of_ne (by
      rw [sq]
      exact Ideal.mul_le_left) heq
    have hex : ∃ g ∈ m, g ∉ m ^ 2 := by
      by_contra h
      push Not at h
      exact heq (le_antisymm hlt.le h)
    obtain ⟨g, hgm, hg2⟩ := hex
    let W : Submodule K A := Submodule.span K ({g} : Set A) ⊔ (m ^ 2).restrictScalars K
    have hW_le : W ≤ m.restrictScalars K :=
      sup_le (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hgm)) hlt.le
    have h2_lt_W : (m ^ 2).restrictScalars K < W := by
      refine lt_of_le_of_ne le_sup_right ?_
      intro hWeq
      have hgW : g ∈ W := Submodule.mem_sup_left (Submodule.subset_span (Set.mem_singleton g))
      rw [← hWeq] at hgW
      exact hg2 hgW
    have hfr_lt : Module.finrank K ((m ^ 2).restrictScalars K) < Module.finrank K W := by
      have hle := Submodule.finrank_mono h2_lt_W.le
      rcases eq_or_lt_of_le hle with hfr_eq | hfr_lt
      · exact absurd (Submodule.eq_of_le_of_finrank_eq h2_lt_W.le hfr_eq) h2_lt_W.ne
      · exact hfr_lt
    have hW_fr_le : Module.finrank K W ≤ Module.finrank K (m.restrictScalars K) :=
      Submodule.finrank_mono hW_le
    have hW_eq : W = m.restrictScalars K :=
      Submodule.eq_of_le_of_finrank_eq hW_le (by omega)
    have hm_le2 : m ≤ Ideal.span ({g} : Set A) ⊔ m ^ 2 := by
      intro x hx
      have hxW : x ∈ W := hW_eq ▸ hx
      obtain ⟨u, hu, z, hz, rfl⟩ := Submodule.mem_sup.mp hxW
      refine Submodule.add_mem _ ?_ (Submodule.mem_sup_right hz)
      have huA : u ∈ Ideal.span ({g} : Set A) := by
        obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hu
        rw [Algebra.smul_def]
        exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_singleton g))
      exact Submodule.mem_sup_left huA
    have hm_le_pow : ∀ k : ℕ, 1 ≤ k → m ≤ Ideal.span ({g} : Set A) ⊔ m ^ k := by
      intro k hk
      induction k with
      | zero => omega
      | succ k ih =>
        rcases Nat.eq_zero_or_pos k with rfl | hkpos
        · simp
        · refine le_trans (ih hkpos) (sup_le le_sup_left ?_)
          have hk1 : m ^ k = m * m ^ (k - 1) := by
            conv_lhs => rw [← Nat.sub_add_cancel hkpos, pow_succ']
          rw [hk1, Ideal.mul_le]
          intro x hx y hy
          have hx' : x ∈ Ideal.span ({g} : Set A) ⊔ m ^ 2 := hm_le2 hx
          obtain ⟨u, hu, z, hz, rfl⟩ := Submodule.mem_sup.mp hx'
          rw [add_mul]
          refine Submodule.add_mem _ ?_ ?_
          · exact Submodule.mem_sup_left (Ideal.mul_mem_right y _ hu)
          · refine Submodule.mem_sup_right ?_
            have hpow : m ^ 2 * m ^ (k - 1) = m ^ (k + 1) := by
              rw [← pow_add]
              congr 1
              omega
            rw [← hpow]
            exact Ideal.mul_mem_mul hz hy
    obtain ⟨L, hL⟩ := maximalIdeal_nilpotent K (A := A)
    have hL1 : m ^ (L + 1) = ⊥ := by
      rw [pow_succ, hL, ← Ideal.zero_eq_bot, zero_mul]
    have hm_le : m ≤ Ideal.span ({g} : Set A) := by
      have h := hm_le_pow (L + 1) (Nat.succ_pos L)
      rw [hL1, sup_bot_eq] at h
      exact h
    refine ⟨g, hgm, le_antisymm hm_le ?_⟩
    rw [Ideal.span_le, Set.singleton_subset_iff]
    exact hgm

private lemma all_ideals_pow_of_principal_maximalIdeal (K : Type) {A : Type}
    [Field K] [CommRing A] [Algebra K A] [Module.Finite K A] [IsLocalRing A]
    {g : A} (hg : IsLocalRing.maximalIdeal A = Ideal.span ({g} : Set A)) :
    ∃ L : ℕ, ∀ J : Ideal A, J = ⊥ ∨ ∃ k < L, J = IsLocalRing.maximalIdeal A ^ k := by
  set m := IsLocalRing.maximalIdeal A
  obtain ⟨L, hL⟩ := maximalIdeal_nilpotent K (A := A)
  refine ⟨L, fun J => ?_⟩
  by_cases hJ : J = ⊥
  · exact Or.inl hJ
  · right
    classical
    have hex : ∃ n, ¬ J ≤ m ^ n := ⟨L, by
      rw [hL]
      exact fun h => hJ (le_bot_iff.mp h)⟩
    let t := Nat.find hex
    have ht_spec : ¬ J ≤ m ^ t := Nat.find_spec hex
    have ht_le : t ≤ L := Nat.find_min' hex (by
      rw [hL]
      exact fun h => hJ (le_bot_iff.mp h))
    have ht_pos : 1 ≤ t := by
      by_contra h0
      have ht0 : t = 0 := by omega
      apply ht_spec
      rw [ht0, pow_zero, Ideal.one_eq_top]
      exact le_top
    let k := t - 1
    have hk_lt : k < L := by omega
    have hJk : J ≤ m ^ k := by
      by_contra hnot
      have := Nat.find_min hex (show k < t by omega)
      exact this hnot
    have hJk1 : ¬ J ≤ m ^ (k + 1) := by
      have hkt : k + 1 = t := by omega
      rw [hkt]
      exact ht_spec
    refine ⟨k, hk_lt, le_antisymm hJk ?_⟩
    have hex_x : ∃ x ∈ J, x ∉ m ^ (k + 1) := by
      by_contra h
      push Not at h
      exact hJk1 h
    obtain ⟨x, hxJ, hxnot⟩ := hex_x
    have hmk : m ^ k = Ideal.span ({g ^ k} : Set A) := by
      rw [hg, Ideal.span_singleton_pow]
    have hxm : x ∈ Ideal.span ({g ^ k} : Set A) := hmk ▸ hJk hxJ
    obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.mp hxm
    have ha_not_m : a ∉ m := by
      intro ham
      apply hxnot
      rw [pow_succ']
      have hgk : g ^ k ∈ m ^ k := by
        rw [hmk]
        exact Ideal.subset_span (Set.mem_singleton _)
      exact Ideal.mul_mem_mul ham hgk
    have ha_unit : IsUnit a := IsLocalRing.notMem_maximalIdeal.mp ha_not_m
    obtain ⟨u, rfl⟩ := ha_unit
    have hgk_J : g ^ k ∈ J := by
      have h := J.mul_mem_left (↑u⁻¹ : A) hxJ
      simpa [← mul_assoc] using h
    rw [hmk, Ideal.span_le, Set.singleton_subset_iff]
    exact hgk_J

private lemma isUniserial_and_finite_of_finrank_le_two {K A : Type}
    [Field K] [CommRing A] [Algebra K A] [Module.Finite K A] [IsLocalRing A]
    (hm1 : Module.finrank K (A ⧸ IsLocalRing.maximalIdeal A) = 1)
    (hm2 : Module.finrank K (A ⧸ (IsLocalRing.maximalIdeal A ^ 2)) ≤ 2) :
    IsUniserial A A ∧ (Set.univ : Set (Ideal A)).Finite := by
  obtain ⟨g, _, hgen⟩ := maximalIdeal_principal_of_finrank_le_two hm1 hm2
  obtain ⟨L, hL⟩ := all_ideals_pow_of_principal_maximalIdeal K hgen
  set m := IsLocalRing.maximalIdeal A
  constructor
  · intro P Q
    rcases hL P with rfl | ⟨k₁, _, rfl⟩
    · exact Or.inl bot_le
    · rcases hL Q with rfl | ⟨k₂, _, rfl⟩
      · exact Or.inr bot_le
      · rcases le_total k₁ k₂ with hle | hle
        · exact Or.inr (Ideal.pow_le_pow_right hle)
        · exact Or.inl (Ideal.pow_le_pow_right hle)
  · have hfin : (insert (⊥ : Ideal A) ((fun k => m ^ k) '' (Finset.range L : Set ℕ))).Finite :=
      ((Finset.finite_toSet (Finset.range L)).image (fun k => m ^ k)).insert ⊥
    refine hfin.subset ?_
    intro J _
    simp only [Finset.coe_range, Set.mem_insert_iff, Set.mem_image, Set.mem_Iio]
    rcases hL J with rfl | ⟨k, hk, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨k, hk, rfl⟩

private lemma finrank_le_two_of_isUniserial_self {K A : Type}
    [Field K] [CommRing A] [Algebra K A] [Module.Finite K A] [IsLocalRing A]
    (hm1 : Module.finrank K (A ⧸ IsLocalRing.maximalIdeal A) = 1)
    (hU : IsUniserial A A) :
    Module.finrank K (A ⧸ (IsLocalRing.maximalIdeal A ^ 2)) ≤ 2 := by
  let e : A ≃ₗ[A] A ⧸ (⊥ : Ideal A) := (Submodule.quotEquivOfEqBot ⊥ rfl).symm
  have hU0 : IsUniserial A (A ⧸ (⊥ : Ideal A)) := isUniserial_of_linearEquiv e hU
  have hbot : (⊥ : Ideal A) ≠ ⊤ := bot_ne_top
  obtain ⟨g, hg, hgen⟩ := exists_gen_maximalIdeal_any K hU0 hbot
  have hbound := finrank_top_le_pow_sup_add hm1 hg hgen 2
  rw [sup_bot_eq] at hbound
  have htot := finrank_quot_add_finrank_ideal (K := K) (IsLocalRing.maximalIdeal A ^ 2)
  omega

private lemma infinite_uniserial_ideals_of_finrank_ge_three {K A : Type}
    [Field K] [CommRing A] [Algebra K A] [Module.Finite K A] [IsLocalRing A]
    [Infinite K]
    (hm1 : Module.finrank K (A ⧸ IsLocalRing.maximalIdeal A) = 1)
    (hm2 : 3 ≤ Module.finrank K (A ⧸ (IsLocalRing.maximalIdeal A ^ 2))) :
    {I : Ideal A | IsUniserial A (A ⧸ I)}.Infinite := by
  set m := IsLocalRing.maximalIdeal A
  let mK : Submodule K A := m.restrictScalars K
  let m2K : Submodule K A := (m ^ 2).restrictScalars K
  have hm2_le : m2K ≤ mK := by
    intro x hx
    change x ∈ m ^ 2 at hx
    rw [sq] at hx
    exact Ideal.mul_le_left hx
  let U : Submodule K mK := m2K.comap mK.subtype
  let Q := mK ⧸ U
  have h1 := finrank_quot_add_finrank_ideal (K := K) m
  have h2 := finrank_quot_add_finrank_ideal (K := K) (m ^ 2)
  have hU_fr : Module.finrank K U = Module.finrank K m2K := by
    let eU : U ≃ₗ[K] m2K :=
      { toFun := fun x => ⟨x.1.1, x.2⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        invFun := fun y => ⟨⟨y.1, hm2_le y.2⟩, y.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    exact eU.finrank_eq
  have hQ_sum : Module.finrank K Q + Module.finrank K U = Module.finrank K mK :=
    Submodule.finrank_quotient_add_finrank U
  have h1' : Module.finrank K (A ⧸ m) + Module.finrank K mK = Module.finrank K A := h1
  have h2' : Module.finrank K (A ⧸ m ^ 2) + Module.finrank K m2K = Module.finrank K A := h2
  have hQ_ge : 2 ≤ Module.finrank K Q := by omega
  have : Module.Finite K mK := inferInstance
  have : Module.Finite K Q := inferInstance
  let b := Module.finBasis K Q
  let i0 : Fin (Module.finrank K Q) := ⟨0, by omega⟩
  let i1 : Fin (Module.finrank K Q) := ⟨1, by omega⟩
  have hi01 : i0 ≠ i1 := by
    intro h
    have := congrArg Fin.val h
    simp [i0, i1] at this
  let φ0 : Q →ₗ[K] K := b.coord i0
  let φ1 : Q →ₗ[K] K := b.coord i1
  let π : mK →ₗ[K] Q := U.mkQ
  let f : K → (mK →ₗ[K] K) := fun c => (φ0 + c • φ1).comp π
  obtain ⟨x0, hx0⟩ := Submodule.Quotient.mk_surjective U (b i0)
  obtain ⟨x1, hx1⟩ := Submodule.Quotient.mk_surjective U (b i1)
  have hf_x0 : ∀ c : K, f c x0 = 1 := by
    intro c
    change (φ0 + c • φ1) (π x0) = 1
    have hπ0 : π x0 = b i0 := hx0
    rw [hπ0]
    simp [φ0, φ1, hi01]
  have hf_x1 : ∀ c : K, f c x1 = c := by
    intro c
    change (φ0 + c • φ1) (π x1) = c
    have hπ1 : π x1 = b i1 := hx1
    rw [hπ1]
    simp [φ0, φ1, hi01.symm]
  have hf_surj : ∀ c : K, Function.Surjective (f c) := by
    intro c r
    refine ⟨r • x0, ?_⟩
    rw [map_smul, hf_x0 c, smul_eq_mul, mul_one]
  let W : K → Submodule K A := fun c => (LinearMap.ker (f c)).map mK.subtype
  have hW_le_m : ∀ c : K, W c ≤ mK := by
    intro c
    rintro x ⟨y, _, rfl⟩
    exact y.2
  have hm2_le_W : ∀ c : K, m2K ≤ W c := by
    intro c x hx
    refine ⟨⟨x, hm2_le hx⟩, ?_, rfl⟩
    change f c ⟨x, hm2_le hx⟩ = 0
    change (φ0 + c • φ1) (π ⟨x, hm2_le hx⟩) = 0
    have hzero : π ⟨x, hm2_le hx⟩ = 0 := (Submodule.Quotient.mk_eq_zero U).mpr hx
    rw [hzero, map_zero]
  let mkIdeal : K → Ideal A := fun c =>
    { toAddSubmonoid := (W c).toAddSubmonoid
      smul_mem' := fun a x hx => by
        change a * x ∈ W c
        obtain ⟨r, hr⟩ := exists_sub_mem_maximalIdeal hm1 a
        set t := a - algebraMap K A r
        have ha : a = algebraMap K A r + t := by simp [t]
        rw [ha, add_mul, ← Algebra.smul_def]
        refine (W c).add_mem ((W c).smul_mem r hx) ?_
        apply hm2_le_W c
        change t * x ∈ m ^ 2
        rw [sq]
        exact Ideal.mul_mem_mul hr (hW_le_m c hx) }
  have hI_inj : Function.Injective mkIdeal := by
    intro c₁ c₂ hEq
    have hmem1 : (x1 - c₁ • x0).1 ∈ mkIdeal c₁ := by
      refine ⟨x1 - c₁ • x0, ?_, rfl⟩
      change f c₁ (x1 - c₁ • x0) = 0
      rw [map_sub, map_smul, hf_x1 c₁, hf_x0 c₁, smul_eq_mul, mul_one, sub_self]
    rw [hEq] at hmem1
    obtain ⟨y, hyker, hyval⟩ := hmem1
    have hy_eq : y = x1 - c₁ • x0 := Subtype.ext hyval
    have hy0 : f c₂ (x1 - c₁ • x0) = 0 := by
      rw [← hy_eq]
      exact hyker
    rw [map_sub, map_smul, hf_x1 c₂, hf_x0 c₂, smul_eq_mul, mul_one, sub_eq_zero] at hy0
    exact hy0.symm
  have hI_uniserial : ∀ c : K, IsUniserial A (A ⧸ mkIdeal c) := by
    intro c
    have hker_fr : Module.finrank K ((mkIdeal c).restrictScalars K) + 1 =
        Module.finrank K mK := by
      have htot := LinearMap.finrank_range_add_finrank_ker (f c)
      rw [LinearMap.range_eq_top.mpr (hf_surj c), finrank_top, Module.finrank_self] at htot
      have hW_fr : Module.finrank K ((mkIdeal c).restrictScalars K) =
          Module.finrank K (LinearMap.ker (f c)) := by
        have hsub : (mkIdeal c).restrictScalars K = W c := rfl
        rw [hsub]
        exact (Submodule.equivMapOfInjective mK.subtype Subtype.val_injective
          (LinearMap.ker (f c))).finrank_eq.symm
      omega
    have hclassify : ∀ J : Ideal A, mkIdeal c ≤ J → J = mkIdeal c ∨ J = m ∨ J = ⊤ := by
      intro J hIJ
      by_cases hJtop : J = ⊤
      · exact Or.inr (Or.inr hJtop)
      · have hJm : J ≤ m := IsLocalRing.le_maximalIdeal hJtop
        have hfr1 : Module.finrank K ((mkIdeal c).restrictScalars K) ≤
            Module.finrank K (J.restrictScalars K) := Submodule.finrank_mono hIJ
        have hfr2 : Module.finrank K (J.restrictScalars K) ≤
            Module.finrank K mK := Submodule.finrank_mono hJm
        have hcases : Module.finrank K (J.restrictScalars K) =
            Module.finrank K ((mkIdeal c).restrictScalars K) ∨
            Module.finrank K (J.restrictScalars K) = Module.finrank K mK := by omega
        rcases hcases with hEq | hEq
        · exact Or.inl (eq_of_le_of_finrank_eq_ideal hIJ hEq.symm).symm
        · exact Or.inr (Or.inl (eq_of_le_of_finrank_eq_ideal hJm hEq))
    rw [isUniserial_iff_ideals]
    intro J₁ J₂ h₁ h₂
    have hIm : mkIdeal c ≤ m := hW_le_m c
    rcases hclassify J₁ h₁ with rfl | rfl | rfl
    · exact Or.inl h₂
    · rcases hclassify J₂ h₂ with rfl | rfl | rfl
      · exact Or.inr hIm
      · exact Or.inl le_rfl
      · exact Or.inl le_top
    · exact Or.inr le_top
  exact Set.infinite_of_injective_forall_mem hI_inj hI_uniserial

private theorem part4 :
    ∀ (K A : Type) [Field K] [CommRing A] [Algebra K A] [Module.Finite K A] [IsLocalRing A],
      Module.finrank K (A ⧸ IsLocalRing.maximalIdeal A) = 1 →
      (IsUniserial A A ↔ Module.finrank K (A ⧸ (IsLocalRing.maximalIdeal A ^ 2)) ≤ 2) ∧
      (Infinite K →
        ({I : Ideal A | IsUniserial A (A ⧸ I)}.Finite ↔ IsUniserial A A)) := by
  intro K A _ _ _ _ _ hm1
  have hiff : IsUniserial A A ↔ Module.finrank K (A ⧸ (IsLocalRing.maximalIdeal A ^ 2)) ≤ 2 :=
    ⟨finrank_le_two_of_isUniserial_self hm1,
      fun h => (isUniserial_and_finite_of_finrank_le_two hm1 h).1⟩
  refine ⟨hiff, fun hInf => ?_⟩
  let _ := hInf
  constructor
  · intro hFin
    by_contra hnot
    have hge : 3 ≤ Module.finrank K (A ⧸ (IsLocalRing.maximalIdeal A ^ 2)) := by
      have hnot_le : ¬ Module.finrank K (A ⧸ (IsLocalRing.maximalIdeal A ^ 2)) ≤ 2 :=
        fun h => hnot (hiff.mpr h)
      omega
    exact (infinite_uniserial_ideals_of_finrank_ge_three hm1 hge) hFin
  · intro hU
    have hfinAll := (isUniserial_and_finite_of_finrank_le_two hm1 (hiff.mp hU)).2
    exact hfinAll.subset (Set.subset_univ _)

end Part4

end OMA.P_mo_479068_c2

theorem OMA.solution : type_of% @OMA.S_mo_479068_c2.main :=
  ⟨OMA.P_mo_479068_c2.part1,
   OMA.P_mo_479068_c2.part2,
   OMA.P_mo_479068_c2.part3,
   OMA.P_mo_479068_c2.part4⟩
