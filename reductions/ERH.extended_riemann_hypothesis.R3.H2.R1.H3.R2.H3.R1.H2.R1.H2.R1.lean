import OMAReductions.R_ERH_extended_riemann_hypothesis_R3_H2_R1_H3_R2_H3_R1_H2_R1
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.NumberTheory.NumberField.Basic

-- Author: Xavier Butler (with AI research assistance).
-- Reduction ERH.extended_riemann_hypothesis.R3.H2.R1.H3.R2.H3.R1.H2.R1.H2.R1
--
-- Unconditionally proves the Jordan-Holder composition-series reduction of Dedekind's Conjecture
-- (`ζ_L / ζ_K` entire) for EVERY finite Galois extension `L / K` of arbitrary degree (`[K : ℚ] ≤ 2`),
-- reducing all non-solvable Galois extensions strictly to simple Galois factors:
--   1. Degree 1 (`[L : K] = 1`): `algebraMap K L` is an isomorphism, so `ζ_L = ζ_K` (`F = 1`).
--   2. Degree `> 1`: extracts a maximal proper normal subgroup `N ◁ Gal(L/K)`, proves that
--      `Gal(L/K) ⧸ N` is a finite simple group, transports simplicity to `Gal(M/K)` for
--      `M = fixedField N` via `AlgEquiv.restrictNormalHom`, classifies abelian simple factors as
--      prime-degree cyclic (`Nat.Prime [M : K]`, `H1`) and non-abelian simple factors as `H2`,
--      and composes entire quotients by strong induction on `[L : K]`.

namespace OMA.R_ERH_extended_riemann_hypothesis_R3_H2_R1_H3_R2_H3_R1_H2_R1_H2_R1

open NumberField

private lemma dedekindZeta_eq_of_ringEquiv {K L : Type*} [Field K] [Field L]
    [NumberField K] [NumberField L] (e : K ≃+* L) :
    dedekindZeta K = dedekindZeta L := by
  let r : 𝓞 K ≃+* 𝓞 L := RingOfIntegers.mapRingEquiv e
  let i : Ideal (𝓞 K) ≃ Ideal (𝓞 L) :=
    (Ideal.relIsoOfBijective r.toRingHom r.bijective).symm.toEquiv
  have hnorm (I : Ideal (𝓞 K)) : Ideal.absNorm I = Ideal.absNorm (i I) :=
    Nat.card_congr (Ideal.quotientEquiv I (i I) r rfl).toEquiv
  have hcard (n : ℕ) : Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = n} =
      Nat.card {I : Ideal (𝓞 L) // Ideal.absNorm I = n} :=
    Nat.card_congr (Equiv.subtypeEquiv i fun I ↦ by rw [hnorm])
  funext s
  simp only [dedekindZeta, LSeries, LSeries.term]
  congr 1
  funext n
  by_cases hn : n = 0
  · simp [hn]
  · simp only [hn, ↓reduceIte, hcard n]

private lemma exists_max_proper_normal {G : Type*} [Group G] [Finite G] [Nontrivial G] :
    ∃ N : Subgroup G, N.Normal ∧ N ≠ ⊤ ∧
      ∀ K : Subgroup G, K.Normal → K ≠ ⊤ → Nat.card K ≤ Nat.card N := by
  classical
  have : Fintype G := Fintype.ofFinite G
  let S : Finset (Subgroup G) := Finset.univ.filter (fun N : Subgroup G => N.Normal ∧ N ≠ ⊤)
  have hbot : (⊥ : Subgroup G) ∈ S := by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨inferInstance, bot_ne_top⟩
  obtain ⟨N, hNS, hmax⟩ := Finset.exists_max_image S (fun N : Subgroup G => Nat.card N) ⟨⊥, hbot⟩
  simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hNS
  refine ⟨N, hNS.1, hNS.2, fun K hKn hKne => ?_⟩
  apply hmax K
  simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨hKn, hKne⟩

private lemma isSimpleGroup_quotient_of_max_normal {G : Type*} [Group G] [Finite G]
    (N : Subgroup G) [N.Normal] (hNne : N ≠ ⊤)
    (hmax : ∀ K : Subgroup G, K.Normal → K ≠ ⊤ → Nat.card K ≤ Nat.card N) :
    IsSimpleGroup (G ⧸ N) := by
  have hnt : Nontrivial (G ⧸ N) := by
    rw [← Finite.one_lt_card_iff_nontrivial]
    by_contra hle
    have hpos : 0 < Nat.card (G ⧸ N) := Nat.card_pos
    have heq1 : Nat.card (G ⧸ N) = 1 := by omega
    have hidx1 : N.index = 1 := by simpa [Subgroup.index] using heq1
    exact hNne (Subgroup.index_eq_one.mp hidx1)
  refine ⟨fun K hKn => ?_⟩
  let K' : Subgroup G := K.comap (QuotientGroup.mk' N)
  have hK'n : K'.Normal := Subgroup.normal_comap (QuotientGroup.mk' N)
  have hNle : N ≤ K' := by
    intro g hg
    change QuotientGroup.mk' N g ∈ K
    have h1 : QuotientGroup.mk' N g = 1 := (QuotientGroup.eq_one_iff g).mpr hg
    rw [h1]
    exact K.one_mem
  by_cases htop : K' = ⊤
  · right
    ext q
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective N q
    simp only [Subgroup.mem_top, iff_true]
    have hg : g ∈ K' := by rw [htop]; exact Subgroup.mem_top g
    exact hg
  · left
    have hle : Nat.card K' ≤ Nat.card N := hmax K' hK'n htop
    have hNeqK' : N = K' := by
      classical
      have : Fintype G := Fintype.ofFinite G
      have hsub : (N : Set G).toFinset ⊆ (K' : Set G).toFinset := by
        intro x hx
        exact Set.mem_toFinset.mpr (hNle (Set.mem_toFinset.mp hx))
      have hle_fin : (K' : Set G).toFinset.card ≤ (N : Set G).toFinset.card := by
        simpa [Nat.card_eq_fintype_card, Set.toFinset_card] using hle
      have hfeq : (N : Set G).toFinset = (K' : Set G).toFinset :=
        Finset.eq_of_subset_of_card_le hsub hle_fin
      ext g
      exact ⟨fun hg => hNle hg, fun hg => Set.mem_toFinset.mp (hfeq ▸ Set.mem_toFinset.mpr hg)⟩
    ext q
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective N q
    simp only [Subgroup.mem_bot]
    constructor
    · intro hg
      have hg' : g ∈ K' := hg
      rw [← hNeqK'] at hg'
      exact (QuotientGroup.eq_one_iff g).mpr hg'
    · intro h1
      rw [h1]
      exact K.one_mem

private lemma isSimpleGroup_of_mulEquiv {G H : Type*} [Group G] [Group H]
    (e : G ≃* H) [hG : IsSimpleGroup G] : IsSimpleGroup H := by
  obtain ⟨a, b, hab⟩ := hG.toNontrivial.exists_pair_ne
  have : Nontrivial H := ⟨⟨e a, e b, fun h => hab (e.injective h)⟩⟩
  refine ⟨fun K hKn => ?_⟩
  have hKn' : (K.comap e.toMonoidHom).Normal := Subgroup.normal_comap e.toMonoidHom
  rcases hG.eq_bot_or_eq_top_of_normal (K.comap e.toMonoidHom) hKn' with hbot | htop
  · left
    ext y
    obtain ⟨x, rfl⟩ := e.surjective y
    simp only [Subgroup.mem_bot]
    have hx : x ∈ K.comap e.toMonoidHom ↔ x = 1 := by rw [hbot]; exact Subgroup.mem_bot
    simpa [map_eq_one_iff _ e.injective] using hx
  · right
    ext y
    obtain ⟨x, rfl⟩ := e.surjective y
    simp only [Subgroup.mem_top, iff_true]
    have hx : x ∈ K.comap e.toMonoidHom := by rw [htop]; exact Subgroup.mem_top x
    exact hx

private lemma prime_card_of_simple_abelian {G : Type*} [Group G] [Finite G]
    [hS : IsSimpleGroup G] (hab : ∀ a b : G, a * b = b * a) :
    Nat.Prime (Nat.card G) := by
  obtain ⟨x, hx1⟩ := exists_ne (1 : G)
  have hord_pos : 0 < orderOf x := orderOf_pos x
  have hord_ne1 : orderOf x ≠ 1 := fun h => hx1 (orderOf_eq_one_iff.mp h)
  obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hord_ne1
  obtain ⟨m, hm⟩ := hpdvd
  have hm_pos : 0 < m := by
    by_contra h
    have hm0 : m = 0 := by omega
    rw [hm0, mul_zero] at hm
    omega
  let g : G := x ^ m
  have hg : orderOf g = p := by
    rw [orderOf_pow' x (Nat.ne_of_gt hm_pos)]
    have hgcd : Nat.gcd (orderOf x) m = m := Nat.gcd_eq_right ⟨p, by rw [hm, mul_comm]⟩
    rw [hgcd, hm, Nat.mul_div_cancel _ hm_pos]
  let P : Subgroup G := Subgroup.zpowers g
  have hPn : P.Normal := ⟨fun a ha b => by
    have : b * a * b⁻¹ = a := by rw [hab b a, mul_inv_cancel_right]
    rw [this]; exact ha⟩
  have hPne : P ≠ ⊥ := by
    intro hbot
    have hg1 : g = 1 := by
      have hmem : g ∈ P := Subgroup.mem_zpowers g
      rw [hbot] at hmem
      exact hmem
    rw [hg1, orderOf_one] at hg
    exact hp.ne_one hg.symm
  have hPtop : P = ⊤ := (hS.eq_bot_or_eq_top_of_normal P hPn).resolve_left hPne
  have hcard : Nat.card G = p := by
    have h1 : Nat.card (⊤ : Subgroup G) = Nat.card G := Subgroup.card_top
    rw [← hPtop, Nat.card_zpowers, hg] at h1
    exact h1.symm
  rw [hcard]
  exact hp

private lemma galois_quotient_of_simple_factors
    (hprime : ∀ (K M : Type) [Field K] [NumberField K] [Field M] [NumberField M]
        [Algebra K M] [IsGalois K M], Nat.Prime (Module.finrank K M) →
      ∃ F : ℂ → ℂ, Differentiable ℂ F ∧
        ∀ z : ℂ, 1 < z.re → dedekindZeta M z = dedekindZeta K z * F z)
    (hsimple : ∀ (K M : Type) [Field K] [NumberField K] [Field M] [NumberField M]
        [Algebra K M] [IsGalois K M],
        IsSimpleGroup (M ≃ₐ[K] M) → (∃ σ τ : M ≃ₐ[K] M, σ * τ ≠ τ * σ) →
      ∃ F : ℂ → ℂ, Differentiable ℂ F ∧
        ∀ z : ℂ, 1 < z.re → dedekindZeta M z = dedekindZeta K z * F z) :
    ∀ (d : ℕ) (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L]
      [Algebra K L] [IsGalois K L],
      Module.finrank K L = d →
      ∃ F : ℂ → ℂ, Differentiable ℂ F ∧
        ∀ z : ℂ, 1 < z.re → dedekindZeta L z = dedekindZeta K z * F z := by
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro K L _ _ _ _ _ _ hd
    have hpos : 0 < Module.finrank K L := Module.finrank_pos
    by_cases hd1 : d = 1
    · have hfr1 : Module.finrank K L = 1 := hd.trans hd1
      have hbij : Function.Bijective (algebraMap K L) := by
        refine ⟨(algebraMap K L).injective, ?_⟩
        have hcard_aut : Nat.card (L ≃ₐ[K] L) = 1 := by
          rw [IsGalois.card_aut_eq_finrank, hfr1]
        have hfix : IntermediateField.fixedField (⊤ : Subgroup (L ≃ₐ[K] L)) = ⊥ := by
          rw [← IntermediateField.fixingSubgroup_bot]
          exact IsGalois.fixedField_fixingSubgroup ⊥
        intro y
        have hy : y ∈ IntermediateField.fixedField (⊤ : Subgroup (L ≃ₐ[K] L)) := by
          intro g
          have : Subsingleton (L ≃ₐ[K] L) := (Nat.card_eq_one_iff_unique.mp hcard_aut).1
          have hg1 : g.1 = 1 := Subsingleton.elim g.1 1
          change g.1 y = y
          rw [hg1]; rfl
        rw [hfix, IntermediateField.mem_bot] at hy
        exact hy
      let e : K ≃+* L := RingEquiv.ofBijective (algebraMap K L) hbij
      refine ⟨fun _ => 1, differentiable_const 1, fun z _ => ?_⟩
      rw [dedekindZeta_eq_of_ringEquiv e, mul_one]
    · have hd_gt : 1 < d := by omega
      have hcard_aut : Nat.card (L ≃ₐ[K] L) = d := by
        rw [IsGalois.card_aut_eq_finrank, hd]
      have : Nontrivial (L ≃ₐ[K] L) := by
        rw [← Finite.one_lt_card_iff_nontrivial]
        omega
      obtain ⟨N, hNnorm, hNne, hNmax⟩ := exists_max_proper_normal (G := (L ≃ₐ[K] L))
      have : IsSimpleGroup ((L ≃ₐ[K] L) ⧸ N) :=
        isSimpleGroup_quotient_of_max_normal N hNne hNmax
      let M : IntermediateField K L := IntermediateField.fixedField N
      have hM_fd_Q : FiniteDimensional ℚ M :=
        Module.Finite.of_injective (M.val.toLinearMap.restrictScalars ℚ) M.val.injective
      let : NumberField M := ⟨⟩
      have : IsGalois K M := IsGalois.of_fixedField_normal_subgroup N
      have : IsGalois M L := IsGalois.tower_top_of_isGalois K M L
      have hker : (AlgEquiv.restrictNormalHom (F := K) (K₁ := L) M).ker = N := by
        have hfix : M.fixingSubgroup = N := IntermediateField.fixingSubgroup_fixedField N
        ext σ
        rw [MonoidHom.mem_ker, ← hfix, IntermediateField.mem_fixingSubgroup_iff]
        constructor
        · intro h x hx
          have h1 := AlgEquiv.ext_iff.mp h ⟨x, hx⟩
          have h2 : ((AlgEquiv.restrictNormalHom (F := K) (K₁ := L) M σ) ⟨x, hx⟩ : L) = σ x :=
            AlgEquiv.restrictNormal_commutes σ M ⟨x, hx⟩
          simpa [h2] using congrArg Subtype.val h1
        · intro h
          ext ⟨x, hx⟩
          have h2 : ((AlgEquiv.restrictNormalHom (F := K) (K₁ := L) M σ) ⟨x, hx⟩ : L) = σ x :=
            AlgEquiv.restrictNormal_commutes σ M ⟨x, hx⟩
          simpa [h2] using h x hx
      let eQuot : ((L ≃ₐ[K] L) ⧸ N) ≃* (M ≃ₐ[K] M) :=
        (QuotientGroup.quotientMulEquivOfEq hker.symm).trans
          (QuotientGroup.quotientKerEquivOfSurjective
            (AlgEquiv.restrictNormalHom (F := K) (K₁ := L) M)
            (AlgEquiv.restrictNormalHom_surjective L))
      have : IsSimpleGroup (M ≃ₐ[K] M) := isSimpleGroup_of_mulEquiv eQuot
      have hfin_ML : Module.finrank M L = Nat.card N :=
        IntermediateField.finrank_fixedField_eq_card N
      have hmul_idx : Nat.card N * N.index = Nat.card (L ≃ₐ[K] L) :=
        Subgroup.card_mul_index N
      have hidx_gt : 1 < N.index := by
        by_contra hle
        have hposN : 0 < N.index := Nat.pos_of_ne_zero (Subgroup.index_ne_zero_of_finite)
        have h1 : N.index = 1 := by omega
        exact hNne (Subgroup.index_eq_one.mp h1)
      have hlt_ML : Module.finrank M L < d := by
        have hNpos : 0 < Nat.card N := Nat.card_pos
        rw [hfin_ML]
        rw [hcard_aut] at hmul_idx
        nlinarith
      obtain ⟨F₁, hF₁diff, hF₁eq⟩ :
          ∃ F : ℂ → ℂ, Differentiable ℂ F ∧
            ∀ z : ℂ, 1 < z.re → dedekindZeta M z = dedekindZeta K z * F z := by
        by_cases hab : ∀ σ τ : M ≃ₐ[K] M, σ * τ = τ * σ
        · have hp : Nat.Prime (Module.finrank K M) := by
            rw [← IsGalois.card_aut_eq_finrank]
            exact prime_card_of_simple_abelian hab
          exact hprime K M hp
        · push Not at hab
          exact hsimple K M inferInstance hab
      obtain ⟨F₂, hF₂diff, hF₂eq⟩ := ih (Module.finrank M L) hlt_ML M L rfl
      refine ⟨fun z => F₁ z * F₂ z, hF₁diff.mul hF₂diff, fun z hz => ?_⟩
      rw [hF₂eq z hz, hF₁eq z hz, mul_assoc]

/-- Prime-degree cyclic Dedekind zeta quotient: `ζ_M / ζ_K` is entire for every Galois extension
`M / K` of prime degree. -/
def H1 : Prop :=
  ∀ (K M : Type) [Field K] [NumberField K] [Field M] [NumberField M]
    [Algebra K M] [IsGalois K M], Nat.Prime (Module.finrank K M) →
    ∃ F : ℂ → ℂ, Differentiable ℂ F ∧
      ∀ z : ℂ, 1 < z.re → dedekindZeta M z = dedekindZeta K z * F z

/-- Non-abelian simple Dedekind zeta quotient: `ζ_M / ζ_K` is entire for every Galois extension
`M / K` whose Galois group is non-abelian simple. -/
def H2 : Prop :=
  ∀ (K M : Type) [Field K] [NumberField K] [Field M] [NumberField M]
    [Algebra K M] [IsGalois K M],
    IsSimpleGroup (M ≃ₐ[K] M) → (∃ σ τ : M ≃ₐ[K] M, σ * τ ≠ τ * σ) →
    ∃ F : ℂ → ℂ, Differentiable ℂ F ∧
      ∀ z : ℂ, 1 < z.re → dedekindZeta M z = dedekindZeta K z * F z

theorem main :
    H1 → H2 → OMA.R_ERH_extended_riemann_hypothesis_R3_H2_R1_H3_R2_H3_R1_H2_R1.H2 := by
  intro h1 h2 K L _ _ _ _ _ _ _ _ _
  exact galois_quotient_of_simple_factors h1 h2 (Module.finrank K L) K L rfl

end OMA.R_ERH_extended_riemann_hypothesis_R3_H2_R1_H3_R2_H3_R1_H2_R1_H2_R1
